import ForestCliqueEquality.CliqueMaximum

open scoped BigOperators Topology Matrix

namespace ForestCliqueEquality.Clique

variable {C : Type*} [Fintype C] [DecidableEq C]
variable (M : Matrix C C ℝ) (hs : ∀ i j, M i j = M j i) (hn : ∀ i j, 0 ≤ M i j)

def rowWeights (w : C → ℝ) (i : C) : C → ℝ := fun j => w j * M i j

omit [Fintype C] [DecidableEq C] in
include hn in
theorem rowWeights_nonneg {w : C → ℝ} (hw : ∀ i, 0 ≤ w i) (i j : C) :
    0 ≤ rowWeights M w i j := mul_nonneg (hw j) (hn i j)

private theorem weighted_rows (w : C → ℝ) :
    ∑ i, w i * ∑ j, rowWeights M w i j = M.toBilin' w w := by
  simp only [Matrix.toBilin'_apply, rowWeights, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq C] in
private theorem sum_positive_coord {w : C → ℝ} (hw : w ∈ stdSimplex ℝ C) :
    ∃ i, 0 < w i := by
  by_contra! h
  have hz (i : C) : w i = 0 := le_antisymm (h i) (hw.1 i)
  have hsum := hw.2
  simp [hz] at hsum

omit [DecidableEq C] in
private theorem scale_from_simplex (n : ℕ) (hN : n ≠ 0)
    (h : ∀ w ∈ stdSimplex ℝ C, partition M hs n w ≤ 1)
    {w : C → ℝ} (hw : ∀ i, 0 ≤ w i) :
    partition M hs n w ≤ (∑ i, w i)^n := by
  let s : ℝ := ∑ i, w i
  have hnonneg : 0 ≤ s := Finset.sum_nonneg fun i _ => hw i
  rcases hnonneg.eq_or_lt with h0 | hp
  · have hw0 (i : C) : w i = 0 := by
      have hle := Finset.single_le_sum (fun (j : C) (_ : j ∈ Finset.univ) => hw j)
        (Finset.mem_univ i)
      exact le_antisymm (hle.trans_eq h0.symm) (hw i)
    have hform : w = fun i => (0 : ℝ) * w i := by funext i; simp [hw0]
    have he : partition M hs n w = 0 := by
      conv_lhs => rw [hform, partition_scale, zero_pow hN, zero_mul]
    change partition M hs n w ≤ s^n
    rw [he, ← h0, zero_pow hN]
  · let u (i : C) := w i / s
    have hu : u ∈ stdSimplex ℝ C := by
      refine ⟨fun i => div_nonneg (hw i) hp.le, ?_⟩
      show (∑ i, w i / s) = 1
      rw [← Finset.sum_div]
      exact div_self hp.ne'
    have he : w = fun i => s * u i := by
      funext i
      change w i = s * (w i / s)
      rw [mul_comm s, div_mul_cancel₀ _ hp.ne']
    calc
      partition M hs n w = s^n * partition M hs n u := by
        conv_lhs => rw [he, partition_scale]
      _ ≤ s^n := by exact mul_le_of_le_one_right (pow_nonneg hp.le _) (h _ hu)

include hn in
/-- If the rooted upper bound applies below a simplex maximum at height at
least one, every supported row has mass one. -/
private theorem balanced_at_max {n : ℕ} (hn' : n ≠ 0)
    (hquad : ∀ w : C → ℝ, (∀ i, 0 ≤ w i) → M.toBilin' w w ≤ (∑ i, w i)^2)
    (hprev : ∀ w ∈ stdSimplex ℝ C, partition M hs n w ≤ 1)
    {w : C → ℝ} (hw : w ∈ stdSimplex ℝ C)
    (hmax : IsMaxOn (partition M hs (n+1)) (stdSimplex ℝ C) w)
    (hp : 1 ≤ partition M hs (n+1) w) :
    (∀ i, 0 < w i → ∑ j, rowWeights M w i j = 1) ∧ M.toBilin' w w = 1 ∧
      partition M hs (n+1) w ≤ 1 := by
  let r (i : C) : ℝ := ∑ j, rowWeights M w i j
  have hr (i : C) : 0 ≤ r i := Finset.sum_nonneg fun j _ => rowWeights_nonneg M hn hw.1 i j
  have hroot (i : C) (hi : 0 < w i) : partition M hs (n+1) w ≤ r i ^ n := by
    rw [root_value_on_support M hs hw hmax hi]
    exact scale_from_simplex M hs n hn' hprev (rowWeights_nonneg M hn hw.1 i)
  have hge (i : C) (hi : 0 < w i) : 1 ≤ r i := by
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (hr i) hn'
    rw [one_pow] at hlt
    exact (not_lt_of_ge (hp.trans (hroot i hi))) hlt
  have hnonneg (i : C) : 0 ≤ w i * (r i - 1) := by
    rcases (hw.1 i).eq_or_lt with h | h
    · simp [← h]
    · exact mul_nonneg h.le (sub_nonneg.mpr (hge i h))
  have hsum : (∑ i, w i * (r i - 1)) = M.toBilin' w w - 1 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw.2]
    rw [← weighted_rows M]
  have hq : M.toBilin' w w ≤ 1 := by simpa [hw.2] using hquad w hw.1
  have hz : ∑ i, w i * (r i - 1) = 0 :=
    le_antisymm (by rw [hsum]; linarith) (Finset.sum_nonneg fun i _ => hnonneg i)
  have he (i : C) (hi : 0 < w i) : r i = 1 := by
    have hi0 := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hnonneg j) (Finset.mem_univ i)
    rw [hz] at hi0
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp (le_antisymm hi0 (hnonneg i))).resolve_left hi.ne')
  obtain ⟨i, hi⟩ := sum_positive_coord hw
  exact ⟨he, by linarith [hsum, hz], by simpa [he i hi] using hroot i hi⟩

include hn in
theorem simplex_bound_and_quadratic_eq (n : ℕ)
    (hquad : ∀ w : C → ℝ, (∀ i, 0 ≤ w i) → M.toBilin' w w ≤ (∑ i, w i)^2) :
    (∀ w ∈ stdSimplex ℝ C, partition M hs (n+2) w ≤ 1) ∧
      (∀ w ∈ stdSimplex ℝ C, partition M hs (n+2) w = 1 → M.toBilin' w w = 1) := by
  induction n with
  | zero =>
    constructor
    · intro w hw
      simpa [partition_two, hw.2] using hquad w hw.1
    · intro w _ h
      simpa [partition_two] using h
  | succ n ih =>
    have hn' : n+2 ≠ 0 := by omega
    have hle (w : C → ℝ) (hw : w ∈ stdSimplex ℝ C) : partition M hs (n+2+1) w ≤ 1 := by
      obtain ⟨v, hv, hmax⟩ := exists_max M hs (n := n+2+1) hw
      refine (hmax hw).trans ?_
      by_cases h : 1 ≤ partition M hs (n+2+1) v
      · exact (balanced_at_max M hs hn hn' hquad ih.1 hv hmax h).2.2
      · exact le_of_not_ge h
    constructor
    · intro w hw
      exact hle w hw
    · intro w hw h
      have h' : partition M hs (n+2+1) w = 1 := h
      have hm : IsMaxOn (partition M hs (n+2+1)) (stdSimplex ℝ C) w :=
        fun x hx => (hle x hx).trans_eq h'.symm
      exact (balanced_at_max M hs hn hn' hquad ih.1 hw hm h'.ge).2.1

include hn in
theorem bound_of_quadratic (n : ℕ)
    (hquad : ∀ w : C → ℝ, (∀ i, 0 ≤ w i) → M.toBilin' w w ≤ (∑ i, w i)^2)
    {w : C → ℝ} (hw : ∀ i, 0 ≤ w i) :
    partition M hs (n+2) w ≤ (∑ i, w i)^(n+2) :=
  scale_from_simplex M hs (n+2) (by omega)
    (simplex_bound_and_quadratic_eq M hs hn n hquad).1 hw

omit [DecidableEq C] in
private theorem quadratic_interior_psd (D : LinearMap.BilinForm ℝ (C → ℝ))
    (hD : ∀ w : C → ℝ, (∀ i, 0 ≤ w i) → 0 ≤ D w w)
    {w : C → ℝ} (hw : ∀ i, 0 < w i) (hz : D w w = 0) :
    ∀ z, 0 ≤ D z z := by
  intro z
  let t : ℝ := (1 + ∑ i, |z i| / w i)⁻¹
  have ht : 0 < t := by
    unfold t
    exact inv_pos.mpr (by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
      div_nonneg (abs_nonneg (z i)) (hw i).le)])
  have hsmall (i : C) : t * |z i| ≤ w i := by
    have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
      div_nonneg (abs_nonneg (z j)) (hw j).le) (Finset.mem_univ i)
    have hsum : 0 ≤ ∑ j, |z j| / w j := Finset.sum_nonneg fun j _ =>
      div_nonneg (abs_nonneg (z j)) (hw j).le
    unfold t
    rw [← div_eq_inv_mul, div_le_iff₀ (by linarith)]
    have hi' : |z i| / w i ≤ 1 + ∑ j, |z j| / w j := hi.trans (by linarith)
    simpa only [mul_comm] using (div_le_iff₀ (hw i)).mp hi'
  have hp := hD (w + t • z) (fun i => by
    change 0 ≤ w i + t * z i
    have := mul_le_mul_of_nonneg_left (neg_abs_le (z i)) ht.le
    linarith [hsmall i])
  have hm := hD (w - t • z) (fun i => by
    change 0 ≤ w i - t * z i
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (le_abs_self (z i)) ht.le).trans (hsmall i)))
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, hz] at hp hm
  by_contra! h
  nlinarith only [hp, hm, mul_neg_of_pos_of_neg (mul_pos ht ht) h]

omit [Fintype C] [DecidableEq C] in
private theorem psd_zero_pair (D : LinearMap.BilinForm ℝ (C → ℝ))
    (hs : ∀ x y, D x y = D y x) (hpsd : ∀ z, 0 ≤ D z z)
    {w : C → ℝ} (hw : D w w = 0) (z : C → ℝ) : D z w = 0 := by
  have h (t : ℝ) : 0 ≤ D z z * (t * t) + (2 * D z w) * t + 0 := by
    have ht := hpsd (t • z + w)
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hw] at ht
    rw [hs w z] at ht
    nlinarith only [ht]
  have hdisc := discrim_le_zero h
  simp only [discrim, mul_zero, sub_zero] at hdisc
  nlinarith only [hdisc, sq_nonneg (D z w)]

/-- The quadratic defect of the entrywise comparison with the all-ones matrix. -/
def defect : Matrix C C ℝ := fun i j => 1 - M i j

private theorem defect_quad (w : C → ℝ) :
    (defect M).toBilin' w w = (∑ i, w i)^2 - M.toBilin' w w := by
  simp only [Matrix.toBilin'_apply, defect, mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib]
  rw [sq, Finset.sum_mul_sum]

include hn in
theorem simplex_eq_imp_ones (n : ℕ)
    (hquad : ∀ w : C → ℝ, (∀ i, 0 ≤ w i) → M.toBilin' w w ≤ (∑ i, w i)^2)
    {w : C → ℝ} (hw : w ∈ stdSimplex ℝ C) (hpos : ∀ i, 0 < w i)
    (heq : partition M hs (n+3) w = 1) :
    ∀ i j, M i j = 1 := by
  have hprevious := simplex_bound_and_quadratic_eq M hs hn n hquad
  have hmax : IsMaxOn (partition M hs (n+3)) (stdSimplex ℝ C) w :=
    fun x hx => ((simplex_bound_and_quadratic_eq M hs hn (n+1) hquad).1 x hx).trans_eq heq.symm
  have hbalance := balanced_at_max M hs hn (n := n+2) (by omega) hquad hprevious.1 hw hmax heq.ge
  let D := defect M
  have hcop (x : C → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ D.toBilin' x x := by
    change 0 ≤ (defect M).toBilin' x x
    rw [defect_quad M]
    exact sub_nonneg.mpr (hquad x hx)
  have hDz : D.toBilin' w w = 0 := by
    change (defect M).toBilin' w w = 0
    rw [defect_quad M, hw.2, hbalance.2.1]
    norm_num
  have hsymD (i j : C) : D i j = D j i := by simp [D, defect, hs i j]
  have hpsd := quadratic_interior_psd D.toBilin' hcop hpos hDz
  have hkernel {x : C → ℝ} (hx : D.toBilin' x x = 0) (i : C) :
      ∑ j, D i j * x j = 0 := by
    have h := psd_zero_pair D.toBilin' (bilin_symm D hsymD) hpsd hx (Pi.single i 1)
    rw [Matrix.toBilin'_apply', single_dotProduct, one_mul] at h
    exact h
  intro i j
  have hrowSum := hbalance.1 i (hpos i)
  have hrowz : D.toBilin' (rowWeights M w i) (rowWeights M w i) = 0 := by
    have hnorm : rowWeights M w i ∈ stdSimplex ℝ C :=
      ⟨rowWeights_nonneg M hn hw.1 i, hrowSum⟩
    have hp : partition M hs (n+2) (rowWeights M w i) = 1 := by
      exact (root_value_on_support M hs hw hmax (hpos i)).symm.trans heq
    change (defect M).toBilin' (rowWeights M w i) (rowWeights M w i) = 0
    rw [defect_quad M, hrowSum, hprevious.2 _ hnorm hp]
    norm_num
  have hz : ∑ k, w k * (D i k)^2 = 0 := by
    have halg : ∑ k, w k * (D i k)^2 =
        (∑ k, D i k * w k) - ∑ k, D i k * rowWeights M w i k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change w k * (1-M i k)^2 = (1-M i k)*w k - (1-M i k)*(w k*M i k)
      ring
    rw [halg, hkernel hDz i, hkernel hrowz i, sub_self]
  have hle := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
    mul_nonneg (hpos k).le (sq_nonneg (D i k))) (Finset.mem_univ j)
  rw [hz] at hle
  have hj : (D i j)^2 = 0 := by
    have hm := le_antisymm hle (mul_nonneg (hpos j).le (sq_nonneg (D i j)))
    exact (mul_eq_zero.mp hm).resolve_left (hpos j).ne'
  have hDij : D i j = 0 := by nlinarith only [hj]
  change 1-M i j = 0 at hDij
  linarith

include hn in
theorem strict_of_not_ones (n : ℕ)
    (hquad : ∀ w : C → ℝ, (∀ i, 0 ≤ w i) → M.toBilin' w w ≤ (∑ i, w i)^2)
    {w : C → ℝ} (hw : ∀ i, 0 < w i) (hM : ¬ ∀ i j, M i j = 1) :
    partition M hs (n+3) w < (∑ i, w i)^(n+3) := by
  have hle : partition M hs (n+3) w ≤ (∑ i, w i)^(n+3) := by
    exact bound_of_quadratic M hs hn (n+1) hquad (fun i => (hw i).le)
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨i, hi⟩ := not_forall.mp hM
  obtain ⟨j, hij⟩ := not_forall.mp hi
  let s := ∑ i, w i
  have hs0 : 0 < s := Finset.sum_pos' (fun i _ => (hw i).le) ⟨i, Finset.mem_univ i, hw i⟩
  let w' (i : C) := w i / s
  have hw' : ∀ i, 0 < w' i := fun i => div_pos (hw i) hs0
  have hw'_sum : ∑ i, w' i = 1 := by
    simp only [w', ← Finset.sum_div]
    exact div_self hs0.ne'
  have hw_scale : w = fun i => s * w' i := by
    funext k
    change w k = s * (w k / s)
    rw [mul_comm s, div_mul_cancel₀ _ hs0.ne']
  have hscale : s^(n+3) * partition M hs (n+3) w' = s^(n+3) := by
    rw [← partition_scale, ← hw_scale]
    exact heq
  have heq' : partition M hs (n+3) w' = 1 := by
    have hp := pow_pos hs0 (n+3)
    exact mul_left_cancel₀ hp.ne' (hscale.trans (mul_one _).symm)
  exact hij (simplex_eq_imp_ones M hs hn n hquad ⟨fun i => (hw' i).le, hw'_sum⟩ hw' heq' i j)

end ForestCliqueEquality.Clique
