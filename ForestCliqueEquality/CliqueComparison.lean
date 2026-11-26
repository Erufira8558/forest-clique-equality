import ForestCliqueEquality.CliqueStrict
import ForestCliqueEquality.DualAttain

open scoped BigOperators

namespace ForestCliqueEquality

variable {C : Type*}

/-- The nonnegative outer-product case in the equality theorem. -/
def HasOuterFactor (H : Matrix C C ℝ) : Prop :=
  ∃ a : C → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ i j, H i j = a i * a j

namespace Clique

variable [Fintype C]

omit [Fintype C] in
/-- Splitting one factor at each end of every clique edge. -/
theorem interaction_rescale (H M : Matrix C C ℝ)
    (hs : ∀ i j, H i j = H j i) (hms : ∀ i j, M i j = M j i)
    (a : C → ℝ) (h : ∀ i j, H i j = (a i * a j) * M i j)
    (d : ℕ) (x : Fin (d+1) → C) :
    interaction H hs x = (∏ i, (a (x i))^d) * interaction M hms x := by
  induction d with
  | zero =>
    rw [interaction_succ H hs x, interaction_succ M hms x]
    simp [interaction, edgeProduct]
  | succ d ih =>
    rw [interaction_succ H hs x, interaction_succ M hms x, ih]
    have hprod :
        (∏ i : Fin (d+1), H (x 0) (x i.succ)) =
          (a (x 0))^(d+1) * (∏ i : Fin (d+1), a (x i.succ)) *
            (∏ i : Fin (d+1), M (x 0) (x i.succ)) := by
      simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    conv_rhs => rw [Fin.prod_univ_succ]
    have htail : (∏ i : Fin (d+1), a (x i.succ)^(d+1)) =
        (∏ i : Fin (d+1), a (x i.succ)^d) * ∏ i : Fin (d+1), a (x i.succ) := by
      simp only [pow_succ, Finset.prod_mul_distrib]
    rw [htail]
    ring

theorem partition_rescale (H M : Matrix C C ℝ)
    (hs : ∀ i j, H i j = H j i) (hms : ∀ i j, M i j = M j i)
    (a : C → ℝ) (h : ∀ i j, H i j = (a i * a j) * M i j)
    (d : ℕ) (w : C → ℝ) :
    partition H hs (d+1) w = partition M hms (d+1) (fun i => w i * (a i)^d) := by
  unfold partition mixed
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [interaction_rescale H M hs hms a h d x, Finset.prod_mul_distrib]
  ring

theorem partition_ones (n : ℕ) (w : C → ℝ) :
    partition (fun _ _ : C => (1 : ℝ)) (fun _ _ => rfl) n w = (∑ i, w i)^n := by
  induction n with
  | zero => simp [partition_zero]
  | succ n ih =>
    rw [partition_succ]
    simp only [mul_one, ih, ← Finset.sum_mul, pow_succ]
    ring

/-- Root of the complete-graph partition function appearing on the right. -/
noncomputable def factor (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (d : ℕ) (w : C → ℝ) : ℝ :=
  (partition H hs (d+1) w) ^ (1 / ((d+1 : ℕ) : ℝ))

theorem factor_zero (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i) (w : C → ℝ) :
    factor H hs 0 w = ∑ i, w i := by simp [factor, partition_one]

theorem factor_one [DecidableEq C] (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (w : C → ℝ) : factor H hs 1 w = Real.sqrt (H.toBilin' w w) := by
  rw [factor, partition_two, Real.sqrt_eq_rpow]
  norm_num

theorem root_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : k ≠ 0) :
    ((x^k : ℝ) ^ (1 / (k : ℝ))) = x := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    show (k : ℝ) * (1 / (k : ℝ)) = 1 by field_simp, Real.rpow_one]

theorem factor_outer (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (a : C → ℝ) (ha : ∀ i, 0 ≤ a i) (h : ∀ i j, H i j = a i * a j)
    (d : ℕ) (w : C → ℝ) (hw : ∀ i, 0 ≤ w i) :
    factor H hs d w = objective w a d := by
  unfold factor
  rw [partition_rescale H (fun _ _ => 1) hs (fun _ _ => rfl) a (by intro i j; rw [mul_one, h]),
    partition_ones, root_pow]
  · rfl
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (pow_nonneg (ha i) _)
  · omega

theorem factor_nonneg (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)
    (hn : ∀ i j, 0 ≤ H i j) (d : ℕ) (w : C → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ factor H hs d w :=
  Real.rpow_nonneg (partition_nonneg H hs hn _ _ hw) _

end Clique

section LocalFactors

variable [Fintype C] [DecidableEq C] [Nonempty C]

/-- The clique factor is bounded by the dual factor, strictly in degree at
least two outside the nonnegative outer-product case. -/
theorem local_clique_comparison (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) (hs : ∀ i j, H i j = H j i)
    (horth : NonposOnOrthogonal H.toBilin') (d : ℕ)
    (w : C → ℝ) (hw : ∀ i, 0 < w i) :
    Clique.factor H hs d w ≤ dualFactor H d w ∧
      (2 ≤ d → ¬ HasOuterFactor H → Clique.factor H hs d w < dualFactor H d w) := by
  rcases d with _ | d
  · rw [Clique.factor_zero]
    exact ⟨le_of_eq (if_pos rfl).symm, by omega⟩
  rcases d with _ | d
  · rw [Clique.factor_one, dual_one H hn hrow hs horth w hw]
    exact ⟨le_rfl, by omega⟩
  let k : ℕ := d+2
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hak := certificate_admissible H hn hrow hs horth w hw
  obtain ⟨a, ha, hopt⟩ := dual_attainment H hn hrow hak k hk w hw
  let M : Matrix C C ℝ := fun i j => H i j / (a i * a j)
  have hm (i j : C) : H i j = (a i * a j) * M i j := by
    change _ = (a i * a j) * (H i j / (a i * a j))
    rw [mul_comm, div_mul_cancel₀ _ (mul_pos (ha.1 i) (ha.1 j)).ne']
  have hms (i j : C) : M i j = M j i := by
    change H i j / (a i * a j) = H j i / (a j * a i)
    rw [hs i j, mul_comm (a i) (a j)]
  have hmn (i j : C) : 0 ≤ M i j :=
    div_nonneg (hn i j) (mul_nonneg (ha.1 i).le (ha.1 j).le)
  have hquad (z : C → ℝ) (hz : ∀ i, 0 ≤ z i) :
      M.toBilin' z z ≤ (∑ i, z i)^2 := by
    refine le_trans (le_of_eq ?_) (ha.2 z hz)
    simp only [Matrix.toBilin'_apply, scaledQuad, M]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  let u (i : C) := w i * (a i)^k
  have hu (i : C) : 0 < u i := mul_pos (hw i) (pow_pos (ha.1 i) _)
  have hsum : 0 ≤ objective w a k := Finset.sum_nonneg fun i _ => (hu i).le
  have hrewrite : Clique.partition H hs (k+1) w = Clique.partition M hms (k+1) u :=
    Clique.partition_rescale H M hs hms a hm k w
  have hroot : 0 < (1 / (((k+1 : ℕ) : ℝ))) := by positivity
  have hpow : Clique.partition M hms (k+1) u ≤ (objective w a k)^(k+1) := by
    simpa only [k, Nat.add_assoc, Nat.reduceAdd] using
      Clique.bound_of_quadratic M hms hmn (d+1) hquad (fun i => (hu i).le)
  change Clique.factor H hs k w ≤ dualFactor H k w ∧
    (2 ≤ k → ¬ HasOuterFactor H → Clique.factor H hs k w < dualFactor H k w)
  rw [hopt]
  constructor
  · rw [Clique.factor, hrewrite, ← Clique.root_pow _ hsum (k+1) (by omega)]
    exact Real.rpow_le_rpow (Clique.partition_nonneg M hms hmn _ _ fun i => (hu i).le) hpow hroot.le
  · intro _ hnot
    have hM : ¬ ∀ i j, M i j = 1 := by
      intro hu'
      exact hnot ⟨a, fun i => (ha.1 i).le, fun i j => by rw [hm i j, hu', mul_one]⟩
    have hlt : Clique.partition M hms (k+1) u < (objective w a k)^(k+1) := by
      simpa only [k, Nat.add_assoc, Nat.reduceAdd] using
        Clique.strict_of_not_ones M hms hmn d hquad hu hM
    rw [Clique.factor, hrewrite, ← Clique.root_pow _ hsum (k+1) (by omega)]
    exact Real.rpow_lt_rpow (Clique.partition_nonneg M hms hmn _ _ fun i => (hu i).le) hlt hroot

theorem dualFactor_positive (H : Matrix C C ℝ) (hn : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) (hs : ∀ i j, H i j = H j i)
    (horth : NonposOnOrthogonal H.toBilin') (d : ℕ)
    (w : C → ℝ) (hw : ∀ i, 0 < w i) : 0 < dualFactor H d w := by
  by_cases hd : d = 0
  · rw [dualFactor, if_pos hd]
    exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  obtain ⟨a, ha, hopt⟩ :=
    dual_attainment H hn hrow (certificate_admissible H hn hrow hs horth w hw) d hd w hw
  rw [hopt]
  exact Finset.sum_pos (fun i _ => mul_pos (hw i) (pow_pos (ha.1 i) _)) Finset.univ_nonempty

end LocalFactors

end ForestCliqueEquality
