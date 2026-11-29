import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80880

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨.or, [7, 9]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [8, 16]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 20]⟩,
    ⟨.or, [15, 21]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.and, [19, 22]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [23, 26]⟩], 27⟩

theorem gateCount : circuit.size = 16 := rfl

end PEqualNP.Outside.L_meta_80880

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_meta_80880 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49131596766 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_80880.circuit, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_80880.circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · exact PEqualNP.Outside.L_meta_80880.gateCount.le.trans (by decide)
  · decide +kernel
