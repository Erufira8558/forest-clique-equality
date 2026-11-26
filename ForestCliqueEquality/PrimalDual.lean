import ForestCliqueEquality.DualAttain
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

open scoped BigOperators Topology Matrix

namespace ForestCliqueEquality

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

omit [Nonempty C] in
private theorem dual_convex_step (H : Matrix C C ℝ) {a b : C → ℝ}
    (ha : Admissible H a) (hb : Admissible H b) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Admissible H (fun i => (1-t)*a i + t*b i) := by
  have hpos (i : C) : 0 < (1-t)*a i + t*b i := by
    by_cases h : t = 0
    · simp [h, ha.1 i]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (ha.1 i).le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) (hb.1 i))
  refine (admissible_iff H hpos).mpr fun z hz => ?_
  have ha0 : 0 ≤ ∑ i, a i * z i := Finset.sum_nonneg fun i _ => mul_nonneg (ha.1 i).le (hz i)
  have hb0 : 0 ≤ ∑ i, b i * z i := Finset.sum_nonneg fun i _ => mul_nonneg (hb.1 i).le (hz i)
  have hA := Real.sqrt_le_sqrt ((admissible_iff H ha.1).mp ha z hz)
  have hB := Real.sqrt_le_sqrt ((admissible_iff H hb.1).mp hb z hz)
  rw [Real.sqrt_sq ha0] at hA
  rw [Real.sqrt_sq hb0] at hB
  have hsum : (∑ i, ((1-t)*a i + t*b i)*z i) =
      (1-t)*(∑ i, a i*z i) + t*(∑ i, b i*z i) := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
  have hle : Real.sqrt (H.toBilin' z z) ≤ ∑ i, ((1-t)*a i+t*b i)*z i := by
    rw [hsum]
    calc
      _ = (1-t)*Real.sqrt (H.toBilin' z z) + t*Real.sqrt (H.toBilin' z z) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hB ht.1)
  by_cases hzq : 0 ≤ H.toBilin' z z
  · simpa only [Real.sq_sqrt hzq] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  · exact (le_of_not_ge hzq).trans (sq_nonneg _)

omit [DecidableEq C] [Nonempty C] in
private theorem objective_first_order (ℓ a b : C → ℝ) {d : ℕ} (hd : d ≠ 0)
    (hmin : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      objective ℓ a d ≤ objective ℓ (fun i => (1-t)*a i + t*b i) d) :
    0 ≤ ∑ i, (ℓ i * a i ^ (d-1)) * (b i - a i) := by
  let f (t : ℝ) := objective ℓ (fun i => (1-t)*a i + t*b i) d
  have hf : HasDerivAt f ((d : ℝ) * ∑ i, (ℓ i * a i ^ (d-1)) * (b i - a i)) 0 := by
    have hi (i : C) : HasDerivAt (fun t : ℝ => (1-t)*a i + t*b i) (b i-a i) 0 := by
      convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (a i)).add
        ((hasDerivAt_id 0).mul_const (b i)) using 1
      simp
      ring
    unfold f objective
    refine (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((hi i).fun_pow d).const_mul (ℓ i))).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  have hloc : IsMinOn f (Set.Icc 0 1) 0 := by
    intro t ht
    simpa [f] using hmin t ht
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Set.Icc (0 : ℝ) 1) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simp
  have hder := hloc.localize.hasFDerivWithinAt_nonneg
    (hasDerivAt_iff_hasFDerivAt.mp hf).hasFDerivWithinAt hcone
  have hs : 0 ≤ (d : ℝ) * ∑ i, (ℓ i * a i ^ (d-1))*(b i-a i) := by simpa using hder
  exact nonneg_of_mul_nonneg_right hs (by exact_mod_cast Nat.pos_of_ne_zero hd)

/-- The dual minimizing coefficients give a primal test vector on the unit sphere. -/
theorem primal_sphere_optimizer (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) (hs : ∀ i j, H i j = H j i)
    (horth : NonposOnOrthogonal H.toBilin') {d : ℕ} (hd : 1 < d) (ℓ : C → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) :
    ∃ y : C → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i ^ ((d : ℝ) / ((d : ℝ)-1))) = 1 ∧
      (Real.sqrt (H.toBilin' (fun i => ℓ i ^ (1 / (d : ℝ)) * y i)
        (fun i => ℓ i ^ (1 / (d : ℝ)) * y i))) ^ d = dualFactor H d ℓ := by
  have hd0 : d ≠ 0 := by omega
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) := zero_lt_one.trans hd'
  let q := (d : ℝ) / ((d : ℝ)-1)
  have hq : 0 < q := div_pos hp (sub_pos.mpr hd')
  have hq' : 1 / (d : ℝ) + 1 / q = 1 := by
    dsimp [q]
    field_simp [hp.ne', (sub_pos.mpr hd').ne']
    ring
  have hqn : ((d - 1 : ℕ) : ℝ) * q = (d : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp [q]
    field_simp [(sub_pos.mpr hd').ne']
  have ha₀ := certificate_admissible H hn hrow hs horth ℓ hℓ
  obtain ⟨a, ha, hopt⟩ := dual_attainment H hn hrow ha₀ d hd0 ℓ hℓ
  let x (i : C) := ℓ i * a i ^ (d-1)
  let A := objective ℓ a d
  have hA : 0 < A := Finset.sum_pos (fun i _ => mul_pos (hℓ i) (pow_pos (ha.1 i) _)) Finset.univ_nonempty
  have hx (i : C) : 0 < x i := mul_pos (hℓ i) (pow_pos (ha.1 i) _)
  let b := certificate H x
  have hb : Admissible H b := certificate_admissible H hn hrow hs horth x hx
  have hfirst : 0 ≤ ∑ i, x i * (b i - a i) := by
    apply objective_first_order ℓ a b hd0
    intro t ht
    rw [← hopt]
    exact dual_le_objective H hd0 ℓ hℓ (dual_convex_step H ha hb ht)
  have hxa : (∑ i, x i*a i) = A := by
    unfold A objective
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x, mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]
  have hQ := quad_pos H hn hrow hx
  let S := Real.sqrt (H.toBilin' x x)
  have hS : 0 < S := Real.sqrt_pos.mpr hQ
  have hxb : (∑ i, x i*b i) = S := by
    change (∑ i, x i*((H *ᵥ x) i/S)) = S
    simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [← show H.toBilin' x x = ∑ i, x i*(H *ᵥ x) i by
      exact Matrix.toBilin'_apply' H x x]
    exact (div_eq_iff hS.ne').mpr (by rw [← sq, Real.sq_sqrt hQ.le])
  have hSA : S = A := by
    rw [Finset.sum_congr rfl (fun i _ => mul_sub (x i) (b i) (a i)),
      Finset.sum_sub_distrib, hxa, hxb] at hfirst
    have h := Real.sqrt_le_sqrt ((admissible_iff H ha.1).mp ha x (fun i => (hx i).le))
    have hsum : (∑ i, a i*x i) = A := by
      simpa only [mul_comm (a _)] using hxa
    rw [hsum, Real.sqrt_sq hA.le] at h
    exact le_antisymm h (sub_nonneg.mp hfirst)
  let D := A ^ (1/q)
  have hD : 0 < D := Real.rpow_pos_of_pos hA _
  have hDq : D ^ q = A := by
    rw [show D = A ^ (1/q) by rfl, ← Real.rpow_mul hA.le, div_mul_cancel₀ _ hq.ne', Real.rpow_one]
  let y (i : C) := (ℓ i ^ (1/q) * a i ^ (d-1))/D
  have hy (i : C) : 0 ≤ y i := div_nonneg
    (mul_nonneg (Real.rpow_nonneg (hℓ i).le _) (pow_nonneg (ha.1 i).le _)) hD.le
  have hyq (i : C) : y i ^ q = ℓ i * a i ^ d / A := by
    unfold y
    rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg (hℓ i).le _) (pow_nonneg (ha.1 i).le _)) hD.le, hDq,
      Real.mul_rpow (Real.rpow_nonneg (hℓ i).le _) (pow_nonneg (ha.1 i).le _),
      ← Real.rpow_mul (hℓ i).le, div_mul_cancel₀ _ hq.ne', Real.rpow_one,
      ← Real.rpow_natCast_mul (ha.1 i).le, hqn, Real.rpow_natCast]
  refine ⟨y, hy, ?_, ?_⟩
  · change ∑ i, y i ^ q = 1
    simp only [hyq, ← Finset.sum_div]
    exact div_self hA.ne'
  have hxy : (fun i => ℓ i ^ (1 / (d : ℝ)) * y i) = D⁻¹ • x := by
    funext i
    unfold y x
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, ← mul_assoc, ← Real.rpow_add (hℓ i), hq']
    rw [Real.rpow_one, div_eq_mul_inv, mul_comm]
    ring
  rw [hopt, hxy, map_smul, map_smul, LinearMap.smul_apply]
  simp only [smul_eq_mul, ← mul_assoc, ← sq]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hD.le)]
  change (D⁻¹*S)^d = A
  rw [hSA, show D⁻¹*A = A ^ (1 / (d : ℝ)) by
    dsimp [D]
    calc
      (A ^ (1/q))⁻¹ * A = (A ^ (1/q))⁻¹ * A ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = A ^ (1 / (d : ℝ)) := by
        rw [← Real.rpow_neg hA.le, ← Real.rpow_add hA]
        congr 1
        linarith [hq']
  , ← Real.rpow_mul_natCast hA.le, div_mul_cancel₀ _ hp.ne', Real.rpow_one]

/-- The primal and dual degree factors agree for strictly positive weights on the active colors. -/
theorem primalFactor_eq_dual (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) (hs : ∀ i j, H i j = H j i)
    (horth : NonposOnOrthogonal H.toBilin') (d : ℕ) (ℓ : C → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) : primalFactor H d ℓ = dualFactor H d ℓ := by
  refine le_antisymm (primalFactor_le_dual H hn hrow hs horth d ℓ hℓ) ?_
  by_cases h0 : d = 0
  · simp [h0, primalFactor, dualFactor]
  by_cases h1 : d = 1
  · subst d
    simpa [primalFactor] using (dual_one H hn hrow hs horth ℓ hℓ).le
  have hd : 1 < d := by omega
  obtain ⟨y, hy, hyq, he⟩ := primal_sphere_optimizer H hn hrow hs horth hd ℓ hℓ
  have ha := certificate_admissible H hn hrow hs horth ℓ hℓ
  rw [primalFactor, if_neg h0, if_neg h1]
  refine le_csSup ⟨dualFactor H d ℓ, ?_⟩ ⟨y, hy, hyq.le, he.symm⟩
  rintro _ ⟨z, hz, hzq, rfl⟩
  exact primal_test_le_dual H ha hd ℓ z hℓ hz hzq

end ForestCliqueEquality
