import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80114

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨.or, [6, 1]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.or, [16, 12]⟩,
    ⟨.and, [20, 19]⟩,
    ⟨.and, [21, 17]⟩,
    ⟨.and, [18, 14]⟩,
    ⟨.or, [24, 0]⟩,
    ⟨.or, [25, 22]⟩,
    ⟨.or, [26, 23]⟩], 27⟩

lemma gateCount : circuit.size = 16 := rfl

end PEqualNP.Outside.L_meta_80114

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_80114 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30493982655 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_80114.circuit, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80114.circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · exact PEqualNP.Outside.L_meta_80114.gateCount.le.trans (by decide)
  · decide +kernel
