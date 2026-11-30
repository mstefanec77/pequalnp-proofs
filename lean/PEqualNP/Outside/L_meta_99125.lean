import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99125

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [6, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [17, 18]⟩], 19⟩

theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp

theorem earlier : ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g →
    ∀ a ∈ g.inputs, a < 6 + k := by
  have h : ∀ k : Fin witness.gates.length, ∀ a ∈ witness.gates[k.val].inputs, a < 6 + k.val := by decide +kernel
  intro k g hk
  obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hk
  subst g
  exact h ⟨k, hb⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem firstTable : ∀ x : Fin 6 → Bool, (witness.wires (List.ofFn x)).getD 13 false =
    (1229782938247304023 : ℕ).testBit (tableIndex x) := by decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem secondTable : ∀ x : Fin 6 → Bool, (witness.wires (List.ofFn x)).getD 19 false =
    (17213018226630388896 : ℕ).testBit (tableIndex x) := by decide +kernel

end PEqualNP.Outside.L_meta_99125

theorem PEqualNP.Outside.L_meta_99125 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1229782938247304023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17213018226630388896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  exact ⟨L_meta_99125.witness, L_meta_99125.fan, by decide, L_meta_99125.earlier, 13, 19, by decide, by decide, L_meta_99125.firstTable, L_meta_99125.secondTable⟩
