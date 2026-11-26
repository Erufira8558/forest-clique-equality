import ForestCliqueEquality.DualBound

open scoped BigOperators

namespace ForestCliqueEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every feasible quadratic test vector gives a lower bound on the dual degree factor. -/
theorem primal_test_le_dual (H : Matrix ι ι ℝ) {a : ι → ℝ} (ha : Admissible H a)
    {d : ℕ} (hd : 1 < d) (ℓ y : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) (hy : ∀ i, 0 ≤ y i)
    (hnorm : ∑ i, y i ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ 1) :
    (Real.sqrt (H.toBilin' (fun i => ℓ i ^ (1 / (d : ℝ)) * y i)
      (fun i => ℓ i ^ (1 / (d : ℝ)) * y i))) ^ d ≤ dualFactor H d ℓ := by
  have hdp : 1 < (d : ℝ) := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := zero_lt_one.trans hdp
  let q := (d : ℝ) / ((d : ℝ) - 1)
  have hpq : (d : ℝ).HolderConjugate q :=
    (Real.holderConjugate_iff_eq_conjExponent hdp).2 rfl
  let x (i : ι) := ℓ i ^ (1 / (d : ℝ)) * y i
  refine le_dual_pos H (by omega) ℓ ha ?_
  intro b hb
  have hx (i : ι) : 0 ≤ x i :=
    mul_nonneg (Real.rpow_nonneg (hℓ i).le _) (hy i)
  have hquad := (admissible_iff H hb.1).1 hb x hx
  have hsum : 0 ≤ ∑ i, b i * x i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hb.1 i).le (hx i)
  have hsqrt := Real.sqrt_le_sqrt hquad
  rw [Real.sqrt_sq hsum] at hsqrt
  let f (i : ι) := b i * ℓ i ^ (1 / (d : ℝ))
  have hf (i : ι) : 0 ≤ f i :=
    mul_nonneg (hb.1 i).le (Real.rpow_nonneg (hℓ i).le _)
  have holder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := f) (g := y) hpq (fun i _ => hf i) (fun i _ => hy i)
  have hf_pow (i : ι) : f i ^ (d : ℝ) = ℓ i * b i ^ d := by
    unfold f
    rw [Real.mul_rpow (hb.1 i).le (Real.rpow_nonneg (hℓ i).le _),
      ← Real.rpow_mul (hℓ i).le, Real.rpow_natCast,
      div_mul_cancel₀ _ hdpos.ne', Real.rpow_one, mul_comm]
  simp only [hf_pow] at holder
  have hq : 0 < q := div_pos hdpos (sub_pos.mpr hdp)
  have hyq : (∑ i, y i ^ q) ^ (1 / q) ≤ 1 :=
    Real.rpow_le_one (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hy i) _)
      hnorm (by positivity)
  have hobj : 0 ≤ objective ℓ b d :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hℓ i).le (pow_nonneg (hb.1 i).le _)
  have hsup : Real.sqrt (H.toBilin' x x) ≤ (objective ℓ b d) ^ (1 / (d : ℝ)) := by
    refine hsqrt.trans ?_
    simp only [x, ← mul_assoc]
    change (∑ i, f i * y i) ≤ _
    exact holder.trans (mul_le_of_le_one_right (Real.rpow_nonneg hobj _) hyq)
  calc
    (Real.sqrt (H.toBilin' x x)) ^ d ≤ ((objective ℓ b d) ^ (1 / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsup _
    _ = objective ℓ b d := by
      rw [← Real.rpow_mul_natCast hobj, div_mul_cancel₀ _ hdpos.ne', Real.rpow_one]

/-- Values of the degree-d quadratic objective, written with the d-th power
of the square root so that the exponent on the objective is a natural number. -/
def primalTestSet (H : Matrix ι ι ℝ) (d : ℕ) (ℓ : ι → ℝ) : Set ℝ :=
  {r | ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧
    (∑ i, y i ^ ((d : ℝ) / ((d : ℝ)-1))) ≤ 1 ∧
    r = (Real.sqrt (H.toBilin' (fun i => ℓ i ^ (1 / (d : ℝ)) * y i)
      (fun i => ℓ i ^ (1 / (d : ℝ)) * y i))) ^ d}

private theorem zero_mem_testSet (H : Matrix ι ι ℝ) {d : ℕ} (hd : 1 < d)
    (ℓ : ι → ℝ) : 0 ∈ primalTestSet H d ℓ := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hq : (d : ℝ) / ((d : ℝ)-1) ≠ 0 :=
    (div_pos (zero_lt_one.trans hd') (sub_pos.mpr hd')).ne'
  have hdn : d ≠ 0 := by omega
  refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
  · simp [Real.zero_rpow hq]
  · simp [Matrix.toBilin'_apply, zero_pow hdn]

private theorem testSet_bdd (H : Matrix ι ι ℝ) {a : ι → ℝ}
    (ha : Admissible H a) {d : ℕ} (hd : 1 < d) (ℓ : ι → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) : BddAbove (primalTestSet H d ℓ) := by
  refine ⟨dualFactor H d ℓ, ?_⟩
  rintro _ ⟨y, hy, hn, rfl⟩
  exact primal_test_le_dual H ha hd ℓ y hℓ hy hn

/-- The paper's degree factor in its quadratic formulation. For d ≥ 2 the
supremum is on the closed nonnegative q-ball. Homogeneity yields the same
value on the q-sphere. -/
noncomputable def primalFactor (H : Matrix ι ι ℝ) (d : ℕ) (ℓ : ι → ℝ) : ℝ :=
  if d = 0 then ∑ i, ℓ i else
    if d = 1 then Real.sqrt (H.toBilin' ℓ ℓ) else sSup (primalTestSet H d ℓ)

theorem primalFactor_le_dual [Nonempty ι] (H : Matrix ι ι ℝ)
    (hH : ∀ i j, 0 ≤ H i j) (hrow : ∀ i, ∃ j, 0 < H i j)
    (hsym : ∀ i j, H i j = H j i) (horth : NonposOnOrthogonal H.toBilin')
    (d : ℕ) (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    primalFactor H d ℓ ≤ dualFactor H d ℓ := by
  by_cases h0 : d = 0
  · simp [primalFactor, dualFactor, h0]
  by_cases h1 : d = 1
  · simpa [primalFactor, h1] using (dual_one H hH hrow hsym horth ℓ hℓ).ge
  have hd : 1 < d := by omega
  rw [primalFactor, if_neg h0, if_neg h1]
  refine csSup_le ⟨0, zero_mem_testSet H hd ℓ⟩ ?_
  rintro _ ⟨y, hy, hn, rfl⟩
  exact primal_test_le_dual H (certificate_admissible H hH hrow hsym horth ℓ hℓ)
    hd ℓ y hℓ hy hn

theorem primalFactor_nonneg (H : Matrix ι ι ℝ)
    {a : ι → ℝ} (ha : Admissible H a) (d : ℕ) (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    0 ≤ primalFactor H d ℓ := by
  by_cases h0 : d = 0
  · rw [primalFactor, if_pos h0]
    exact Finset.sum_nonneg fun i _ => (hℓ i).le
  by_cases h1 : d = 1
  · rw [primalFactor, if_neg h0, if_pos h1]
    exact Real.sqrt_nonneg _
  have hd : 1 < d := by omega
  rw [primalFactor, if_neg h0, if_neg h1]
  exact le_csSup (testSet_bdd H ha hd ℓ hℓ) (zero_mem_testSet H hd ℓ)

/-- The quadratic forest lower bound using the primal test-vector formulation. -/
theorem forest_primal_bound [Nonempty ι] (H : Matrix ι ι ℝ)
    (hH : ∀ i j, 0 ≤ H i j) (hrow : ∀ i, ∃ j, 0 < H i j)
    (hsym : ∀ i j, H i j = H j i) (horth : NonposOnOrthogonal H.toBilin')
    {n : ℕ} (g : LeafForest n) (w : Fin n → ι → ℝ) (hw : ∀ v i, 0 < w v i) :
    g.degreeProduct (primalFactor H) w ≤ g.partition H w := by
  let one : ι → ℝ := fun _ => 1
  have ha := certificate_admissible H hH hrow hsym horth one (fun _ => one_pos)
  calc
    g.degreeProduct (primalFactor H) w ≤ g.degreeProduct (dualFactor H) w :=
      Finset.prod_le_prod (fun v _ => primalFactor_nonneg H ha _ _ (hw v))
        (fun v _ => primalFactor_le_dual H hH hrow hsym horth _ _ (hw v))
    _ ≤ g.partition H w := forest_dual_bound H hH hrow hsym horth g w hw

end ForestCliqueEquality
