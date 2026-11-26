import ForestCliqueEquality.Forest

open scoped BigOperators Matrix

namespace ForestCliqueEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bilin_symm (H : Matrix ι ι ℝ) (hsym : ∀ i j, H i j = H j i)
    (x y : ι → ℝ) : H.toBilin' x y = H.toBilin' y x := by
  simp only [Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hsym j i]
  ring

theorem admissible_iff (H : Matrix ι ι ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    Admissible H a ↔ ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) →
      H.toBilin' z z ≤ (∑ i, a i * z i)^2 := by
  have hscale (z : ι → ℝ) :
      scaledQuad H a (fun i => a i * z i) = H.toBilin' z z := by
    simp only [scaledQuad, Matrix.toBilin'_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(ha i).ne', (ha j).ne']
  constructor
  · intro hh z hz
    have h := hh.2 (fun i => a i * z i) (fun i => mul_nonneg (ha i).le (hz i))
    rwa [hscale] at h
  · intro hh
    refine ⟨ha, ?_⟩
    intro w hw
    let z (i : ι) := w i / a i
    have hz (i : ι) : 0 ≤ z i := div_nonneg (hw i) (ha i).le
    have heq (i : ι) : a i * z i = w i := by
      unfold z
      field_simp [(ha i).ne']
    simpa only [← hscale, heq] using hh z hz

omit [DecidableEq ι] in
theorem mulVec_pos (H : Matrix ι ι ℝ) (hH : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) {x : ι → ℝ} (hx : ∀ i, 0 < x i) (i : ι) :
    0 < (H *ᵥ x) i := by
  obtain ⟨j, hj⟩ := hrow i
  unfold Matrix.mulVec dotProduct
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hH i k) (hx _).le)
    ⟨j, Finset.mem_univ _, mul_pos hj (hx _)⟩

theorem quad_pos [Nonempty ι] (H : Matrix ι ι ℝ) (hH : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    0 < H.toBilin' x x := by
  rw [Matrix.toBilin'_apply']
  exact Finset.sum_pos (fun i _ => mul_pos (hx _) (mulVec_pos H hH hrow hx _))
    Finset.univ_nonempty

/-- Normalized matrix-vector product used as the dual certificate. -/
noncomputable def certificate (H : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => (H *ᵥ x) i / Real.sqrt (H.toBilin' x x)

theorem certificate_admissible [Nonempty ι] (H : Matrix ι ι ℝ)
    (hH : ∀ i j, 0 ≤ H i j) (hrow : ∀ i, ∃ j, 0 < H i j)
    (hsym : ∀ i j, H i j = H j i) (horth : NonposOnOrthogonal H.toBilin')
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    Admissible H (certificate H x) := by
  have hq := quad_pos H hH hrow hx
  have hs : 0 < Real.sqrt (H.toBilin' x x) := Real.sqrt_pos.2 hq
  have ha i : 0 < certificate H x i := div_pos (mulVec_pos H hH hrow hx i) hs
  refine (admissible_iff H ha).2 ?_
  intro z _
  have hg := gram_defect_nonneg H.toBilin' (bilin_symm H hsym) horth hq z
  have hdot :
      (∑ i, certificate H x i * z i) * Real.sqrt (H.toBilin' x x) =
        H.toBilin' x z := by
    rw [bilin_symm H hsym x z, Matrix.toBilin'_apply' H z x]
    simp only [Finset.sum_mul, dotProduct, certificate]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm ((H *ᵥ x) i / _) (z i), mul_assoc, div_mul_cancel₀ _ hs.ne']
  rw [← hdot, mul_pow, Real.sq_sqrt hq.le] at hg
  apply (mul_le_mul_iff_left₀ hq).1
  linarith only [hg, show (∑ i, certificate H x i * z i)^2 * H.toBilin' x x =
    H.toBilin' x x * (∑ i, certificate H x i * z i)^2 from mul_comm _ _]

/-- Degree factor defined by the dual infimum in equation (4) of the paper. -/
noncomputable def dualFactor (H : Matrix ι ι ℝ) (d : ℕ) (ℓ : ι → ℝ) : ℝ :=
  if d = 0 then ∑ i, ℓ i else
    sInf (Set.range fun a : {a // Admissible H a} => objective ℓ a.1 d)

omit [DecidableEq ι] in
private theorem dual_bdd (H : Matrix ι ι ℝ) (ℓ : ι → ℝ) (d : ℕ) (hℓ : ∀ i, 0 < ℓ i) :
    BddBelow (Set.range fun a : {a // Admissible H a} => objective ℓ a.1 d) :=
  ⟨0, by
    rintro r ⟨a, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hℓ i).le (pow_nonneg (a.2.1 i).le _)⟩

omit [DecidableEq ι] in
theorem dual_le_objective (H : Matrix ι ι ℝ) {d : ℕ} (hd : d ≠ 0) (ℓ : ι → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) {a : ι → ℝ} (ha : Admissible H a) :
    dualFactor H d ℓ ≤ objective ℓ a d := by
  rw [dualFactor, if_neg hd]
  exact csInf_le (dual_bdd H ℓ d hℓ) ⟨⟨a, ha⟩, rfl⟩

omit [DecidableEq ι] in
theorem le_dual_pos (H : Matrix ι ι ℝ) {d : ℕ} (hd : d ≠ 0) (ℓ : ι → ℝ)
    {a : ι → ℝ} (ha : Admissible H a) {r : ℝ}
    (hr : ∀ b, Admissible H b → r ≤ objective ℓ b d) : r ≤ dualFactor H d ℓ := by
  rw [dualFactor, if_neg hd]
  exact le_csInf ⟨_, ⟨⟨a, ha⟩, rfl⟩⟩ (by rintro _ ⟨b, rfl⟩; exact hr b.1 b.2)

omit [DecidableEq ι] in
theorem dual_nonneg (H : Matrix ι ι ℝ) {a : ι → ℝ} (ha : Admissible H a)
    (d : ℕ) (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) : 0 ≤ dualFactor H d ℓ := by
  by_cases hd : d = 0
  · simp only [dualFactor, hd, if_true]
    exact Finset.sum_nonneg fun i _ => (hℓ i).le
  · exact le_dual_pos H hd ℓ ha (fun b hb =>
      Finset.sum_nonneg fun i _ => mul_nonneg (hℓ i).le (pow_nonneg (hb.1 i).le _))

theorem dual_one [Nonempty ι] (H : Matrix ι ι ℝ) (hH : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) (hsym : ∀ i j, H i j = H j i)
    (horth : NonposOnOrthogonal H.toBilin') (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    dualFactor H 1 x = Real.sqrt (H.toBilin' x x) := by
  have hq := quad_pos H hH hrow hx
  have hs := Real.sqrt_pos.2 hq
  have ha := certificate_admissible H hH hrow hsym horth x hx
  have hv :
      objective x (certificate H x) 1 = Real.sqrt (H.toBilin' x x) := by
    have hsum : objective x (certificate H x) 1 =
        H.toBilin' x x / Real.sqrt (H.toBilin' x x) := by
      simp only [objective, certificate, pow_one, ← mul_div_assoc, ← Finset.sum_div]
      rw [Matrix.toBilin'_apply']
      rfl
    rw [hsum]
    exact (div_eq_iff hs.ne').2 (by rw [Real.mul_self_sqrt hq.le])
  apply le_antisymm ((dual_le_objective H one_ne_zero x hx ha).trans_eq hv)
  refine le_dual_pos H one_ne_zero x ha ?_
  intro b hb
  have h := (admissible_iff H hb.1).1 hb x (fun i => (hx i).le)
  have hnn : 0 ≤ ∑ i, b i * x i := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hb.1 i).le (hx i).le
  have hc := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hnn] at hc
  simpa only [objective, pow_one, mul_comm] using hc

theorem dual_leaf [Nonempty ι] (H : Matrix ι ι ℝ) (hH : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) (hsym : ∀ i j, H i j = H j i)
    (horth : NonposOnOrthogonal H.toBilin') (d : ℕ) (x ℓ : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hℓ : ∀ i, 0 < ℓ i) :
    dualFactor H 1 x * dualFactor H (d+1) ℓ ≤ dualFactor H d (LeafForest.absorb H x ℓ) := by
  rw [dual_one H hH hrow hsym horth x hx]
  let s := Real.sqrt (H.toBilin' x x)
  have hs : 0 < s := Real.sqrt_pos.2 (quad_pos H hH hrow hx)
  let b := certificate H x
  have hb : Admissible H b := certificate_admissible H hH hrow hsym horth x hx
  have hweights : LeafForest.absorb H x ℓ = fun i => ℓ i * (s * b i) := by
    funext i
    unfold LeafForest.absorb b certificate
    change ℓ i * (∑ j, H i j * x j) = ℓ i * (s * ((H *ᵥ x) i / s))
    rw [mul_comm s, div_mul_cancel₀ _ hs.ne']
    rfl
  cases d with
  | zero =>
    rw [show dualFactor H 0 (LeafForest.absorb H x ℓ) = ∑ i, LeafForest.absorb H x ℓ i from if_pos rfl, hweights]
    have h := mul_le_mul_of_nonneg_left (dual_le_objective H one_ne_zero ℓ hℓ hb) hs.le
    simpa only [objective, pow_one, Finset.mul_sum, mul_left_comm] using h
  | succ d =>
    refine le_dual_pos H (Nat.succ_ne_zero _) _ hb ?_
    intro a ha
    rw [hweights]
    exact leaf_objective_ge H hH ha hb ℓ (d+1) hs.le
      (fun c hc => dual_le_objective H (Nat.succ_ne_zero _) ℓ hℓ hc)

/-- The left forest inequality in the dual representation, for active colors. -/
theorem forest_dual_bound [Nonempty ι] (H : Matrix ι ι ℝ) (hH : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) (hsym : ∀ i j, H i j = H j i)
    (horth : NonposOnOrthogonal H.toBilin') {n : ℕ} (g : LeafForest n)
    (w : Fin n → ι → ℝ) (hw : ∀ v i, 0 < w v i) :
    g.degreeProduct (dualFactor H) w ≤ g.partition H w :=
  LeafForest.lower_bound_of_leaf H
    (fun _ hx _ => mulVec_pos H hH hrow hx _)
    (dualFactor H) (fun _ => if_pos rfl)
    (dual_nonneg H (certificate_admissible H hH hrow hsym horth (fun _ => 1)
      (fun _ => one_pos)))
    (dual_leaf H hH hrow hsym horth) g w hw

end ForestCliqueEquality
