import ForestCliqueEquality.Primal
import Mathlib.Topology.Order.Compact

open scoped BigOperators

namespace ForestCliqueEquality

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]

omit [Nonempty C] in
/-- The quadratic constraints in the dual problem are closed in the coefficients. -/
private theorem isClosed_dualQuadratic (H : Matrix C C ℝ) :
    IsClosed {a : C → ℝ | ∀ z : C → ℝ, (∀ i, 0 ≤ z i) →
      H.toBilin' z z ≤ (∑ i, a i * z i)^2} := by
  let S := {z : C → ℝ // ∀ i, 0 ≤ z i}
  have he :
      {a : C → ℝ | ∀ z : C → ℝ, (∀ i, 0 ≤ z i) →
        H.toBilin' z z ≤ (∑ i, a i * z i)^2} =
      ⋂ z : S, {a : C → ℝ | H.toBilin' z.1 z.1 ≤ (∑ i, a i * z.1 i)^2} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h z => h z.1 z.2, fun h z hz => h ⟨z, hz⟩⟩
  rw [he]
  exact isClosed_iInter (fun z => isClosed_le continuous_const (by fun_prop))

omit [DecidableEq C] [Nonempty C] in
private theorem entry_bound_admissible (H : Matrix C C ℝ) (hH : ∀ i j, 0 ≤ H i j)
    {a : C → ℝ} (ha : Admissible H a) (i j : C) :
    H i j ≤ ((Fintype.card C : ℝ)^2) * (a i * a j) := by
  have hterm (u v : C) : 0 ≤ H u v / (a u * a v) :=
    div_nonneg (hH u v) (mul_nonneg (ha.1 u).le (ha.1 v).le)
  have hi : (∑ v, H i v / (a i * a v)) ≤
      ∑ u, ∑ v, H u v / (a u * a v) :=
    Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hterm u v) (Finset.mem_univ i)
  have hj : H i j / (a i * a j) ≤ ∑ v, H i v / (a i * a v) :=
    Finset.single_le_sum (fun v _ => hterm i v) (Finset.mem_univ j)
  have ha' := ha.2 (fun _ : C => (1 : ℝ)) (fun _ => zero_le_one)
  have hsum : (∑ u, ∑ v, H u v / (a u * a v)) ≤ (Fintype.card C : ℝ)^2 := by
    simpa [scaledQuad] using ha'
  exact (div_le_iff₀ (mul_pos (ha.1 i) (ha.1 j))).mp (hj.trans (hi.trans hsum))

/-- The dual infimum is attained when every color has a positive entry in its row. -/
theorem dual_attainment (H : Matrix C C ℝ) (hH : ∀ i j, 0 ≤ H i j)
    (hrow : ∀ i, ∃ j, 0 < H i j) {a₀ : C → ℝ} (ha₀ : Admissible H a₀)
    (d : ℕ) (hd : d ≠ 0) (ℓ : C → ℝ) (hℓ : ∀ i, 0 < ℓ i) :
    ∃ a, Admissible H a ∧ dualFactor H d ℓ = objective ℓ a d := by
  classical
  let R := objective ℓ a₀ d
  let U (i : C) := max 1 (R / ℓ i)
  let j (i : C) := Classical.choose (hrow i)
  have hj (i : C) : 0 < H i (j i) := Classical.choose_spec (hrow i)
  let N : ℝ := (Fintype.card C : ℝ)^2
  have hN : 0 < N := by unfold N; positivity
  have hU (i : C) : 0 < U i := zero_lt_one.trans_le (le_max_left _ _)
  let L (i : C) := H i (j i) / (N * U (j i))
  have hL (i : C) : 0 < L i := div_pos (hj i) (mul_pos hN (hU _))
  let Q := {a : C → ℝ | ∀ z : C → ℝ, (∀ i, 0 ≤ z i) →
      H.toBilin' z z ≤ (∑ i, a i * z i)^2}
  let K := Set.Icc L U ∩ (Q ∩ {a : C → ℝ | objective ℓ a d ≤ R})
  have hmem {a : C → ℝ} (ha : Admissible H a) (haR : objective ℓ a d ≤ R) : a ∈ K := by
    have haU (i : C) : a i ≤ U i := by
      have hi := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
        mul_nonneg (hℓ k).le (pow_nonneg (ha.1 k).le d)) (Finset.mem_univ i)
      have hi' : ℓ i * (a i)^d ≤ R := hi.trans haR
      by_cases ha1 : a i ≤ 1
      · exact ha1.trans (le_max_left _ _)
      · have hpow := le_self_pow₀ (le_of_not_ge ha1) hd
        refine hpow.trans ((le_div_iff₀ (hℓ i)).mpr ?_ |>.trans (le_max_right _ _))
        simpa [mul_comm] using hi'
    have haL (i : C) : L i ≤ a i := by
      refine (div_le_iff₀ (mul_pos hN (hU _))).mpr ?_
      calc
        H i (j i) ≤ N * (a i * a (j i)) := entry_bound_admissible H hH ha i (j i)
        _ ≤ N * (a i * U (j i)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (haU _) (ha.1 i).le) hN.le
        _ = a i * (N * U (j i)) := by ring
    exact ⟨⟨haL, haU⟩, (admissible_iff H ha.1).mp ha, haR⟩
  have hclosed : IsClosed K := by
    apply isClosed_Icc.inter
    exact (isClosed_dualQuadratic H).inter
      (isClosed_le (by unfold objective; fun_prop) continuous_const)
  have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed fun a ha => ha.1
  have hne : K.Nonempty := ⟨a₀, hmem ha₀ le_rfl⟩
  have hcont : Continuous (fun a : C → ℝ => objective ℓ a d) := by unfold objective; fun_prop
  obtain ⟨a, ha, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  have haA : Admissible H a := (admissible_iff H (fun i => (hL i).trans_le (ha.1.1 i))).mpr ha.2.1
  have hA : ∀ b, Admissible H b → objective ℓ a d ≤ objective ℓ b d := by
    intro b hb
    by_cases ht : objective ℓ b d ≤ R
    · exact hmin (hmem hb ht)
    · exact ha.2.2.trans (le_of_not_ge ht)
  exact ⟨a, haA, le_antisymm (dual_le_objective H hd ℓ hℓ haA) (le_dual_pos H hd ℓ haA hA)⟩

end ForestCliqueEquality
