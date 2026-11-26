import ForestCliqueEquality.CliqueKernel
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open scoped BigOperators Topology

namespace ForestCliqueEquality.Clique

variable {C : Type*} [Fintype C]
variable (H : Matrix C C ℝ) (hs : ∀ i j, H i j = H j i)

/-- The partition function with one specified vertex using a different weight vector. -/
noncomputable def rooted {n : ℕ} (v : Fin n) (w δ : C → ℝ) : ℝ :=
  mixed H hs (fun i : Fin n => if i = v then δ else w)

theorem rooted_succ {n : ℕ} (v : Fin (n+1)) (w δ : C → ℝ) :
    rooted H hs v w δ = ∑ c : C, δ c * partition H hs n (fun b => w b * H c b) := by
  let e : Equiv.Perm (Fin (n+1)) := Equiv.swap v 0
  have he0 : e 0 = v := Equiv.swap_apply_right v 0
  have heq : (fun i : Fin (n+1) => if i = v then δ else w) ∘ e =
      (fun i : Fin (n+1) => if i = 0 then δ else w) := by
    funext i
    have h : e i = v ↔ i = 0 := by rw [← he0, e.injective.eq_iff]
    simp only [Function.comp_apply, h]
  unfold rooted
  rw [← mixed_perm H hs e, heq, mixed_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false, partition]

private theorem continuous_partition (n : ℕ) :
    Continuous (partition H hs n) := by
  unfold partition mixed
  fun_prop

omit [Fintype C] in
private theorem mixed_prod_erase {n : ℕ} (v : Fin n) (x : Fin n → C)
    (w δ : C → ℝ) :
    (∏ i, (if i = v then δ else w) (x i)) =
      (∏ i ∈ (Finset.univ.erase v), w (x i)) * δ (x v) := by
  rw [← Finset.prod_erase_mul _ (fun i => (if i = v then δ else w) (x i)) (Finset.mem_univ v)]
  rw [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [if_neg (Finset.mem_erase.mp hi).1]

theorem partition_deriv {n : ℕ} (w δ : C → ℝ) :
    HasDerivAt (fun t : ℝ => partition H hs n (fun c => w c + t * δ c))
      (∑ v : Fin n, rooted H hs v w δ) 0 := by
  have hbase (x : Fin n → C) (i : Fin n) :
      HasDerivAt (fun t : ℝ => w (x i) + t * δ (x i)) (δ (x i)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ (x i))).const_add (w (x i))
  have hterm (x : Fin n → C) :
      HasDerivAt
        (fun t : ℝ => (∏ i : Fin n, (w (x i) + t * δ (x i))) * interaction H hs x)
        ((∑ v : Fin n, (∏ i ∈ Finset.univ.erase v, w (x i)) * δ (x v)) *
          interaction H hs x) 0 := by
    simpa only [zero_mul, add_zero, smul_eq_mul] using
      (HasDerivAt.fun_finset_prod (u := Finset.univ) (fun i _ => hbase x i)).mul_const
        (interaction H hs x)
  refine (HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hterm x)).congr_deriv ?_
  simp only [Finset.sum_mul, rooted, mixed, mixed_prod_erase]
  exact Finset.sum_comm

variable [DecidableEq C]

/-- All root contributions agree at positive coordinates of a simplex maximizer. -/
theorem root_eq_of_max {n : ℕ} {w : C → ℝ} (hw : w ∈ stdSimplex ℝ C)
    (hmax : IsMaxOn (partition H hs (n+1)) (stdSimplex ℝ C) w)
    {a b : C} (ha : 0 < w a) (hb : 0 < w b) :
    partition H hs n (fun c => w c * H a c) =
      partition H hs n (fun c => w c * H b c) := by
  let δ (c : C) : ℝ := (if c = a then 1 else 0) - (if c = b then 1 else 0)
  have hδsum : ∑ c, δ c = 0 := by simp [δ, Finset.sum_sub_distrib]
  have hlocal : IsLocalMax (fun t : ℝ => partition H hs (n+1) (fun c => w c + t * δ c)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ),
      partition H hs (n+1) (fun c => w c + t * δ c) ≤
        partition H hs (n+1) (fun c => w c + 0 * δ c)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min ha hb)] with t ht
    have ht' : |t| < min (w a) (w b) := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have htA := (abs_lt.mp (ht'.trans_le (min_le_left _ _))).1
    have htB := (abs_lt.mp (ht'.trans_le (min_le_right _ _))).2
    have hmem : (fun c => w c + t * δ c) ∈ stdSimplex ℝ C := by
      refine ⟨?_, ?_⟩
      · intro c
        by_cases hca : c = a
        · subst c
          by_cases hab : a = b
          · simpa [δ, hab] using hw.1 a
          · simp [δ, hab]
            linarith
        · by_cases hcb : c = b
          · subst c
            simp [δ, hca]
            linarith
          · simpa [δ, hca, hcb] using hw.1 c
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hδsum, mul_zero, add_zero, hw.2]
    simpa using hmax hmem
  have hz := hlocal.hasDerivAt_eq_zero (partition_deriv H hs w δ)
  simp only [rooted_succ H hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hz
  have hs' : (∑ c, δ c * partition H hs n (fun b => w b * H c b)) =
      partition H hs n (fun c => w c * H a c) -
        partition H hs n (fun c => w c * H b c) := by
    simp [δ, sub_mul, Finset.sum_sub_distrib]
  rw [hs'] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))

theorem root_value_on_support {n : ℕ} {w : C → ℝ} (hw : w ∈ stdSimplex ℝ C)
    (hmax : IsMaxOn (partition H hs (n+1)) (stdSimplex ℝ C) w)
    {a : C} (ha : 0 < w a) :
    partition H hs (n+1) w = partition H hs n (fun b => w b * H a b) := by
  rw [partition_succ]
  calc
    _ = ∑ c : C, w c * partition H hs n (fun b => w b * H a b) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases (hw.1 c).eq_or_lt with h | h
      · simp [← h]
      · rw [root_eq_of_max H hs hw hmax h ha]
    _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

omit [DecidableEq C] in
theorem exists_max {n : ℕ} {w : C → ℝ} (hw : w ∈ stdSimplex ℝ C) :
    ∃ x ∈ stdSimplex ℝ C, IsMaxOn (partition H hs n) (stdSimplex ℝ C) x :=
  (isCompact_stdSimplex C).exists_isMaxOn ⟨w, hw⟩ (continuous_partition H hs n).continuousOn

end ForestCliqueEquality.Clique
