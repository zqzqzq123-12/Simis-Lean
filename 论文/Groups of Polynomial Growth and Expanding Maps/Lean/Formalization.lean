import Mathlib

namespace Source_003

def hf_n0010 (G : Type*) [Group G] : Prop × Prop :=
  ( (∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H), (∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsSolvable H) )

end Source_003

namespace PaperExtension

def node_n0010_almostNilpotent
    {GroupType : Type*} [Group GroupType]
    (nilpotent : Subgroup GroupType → Prop)
    (finiteIndex : Subgroup GroupType → Prop) : Prop :=
  ∃ subgroup, nilpotent subgroup ∧ finiteIndex subgroup

end PaperExtension

namespace PaperProgress

theorem almostNilpotent_implies_almostSolvable
    {G : Type*} [Group G]
    (h : (Source_003.hf_n0010 G).1) :
    (Source_003.hf_n0010 G).2 := by
  rcases h with ⟨H, hindex, hnil⟩
  letI : Group.IsNilpotent H := hnil
  exact ⟨H, hindex, inferInstance⟩

end PaperProgress

namespace PaperProgress

theorem sourceAlmostNilpotent_iff_extension
    {G : Type*} [Group G] :
    (Source_003.hf_n0010 G).1 ↔
      PaperExtension.node_n0010_almostNilpotent
        (fun H : Subgroup G => Group.IsNilpotent H)
        (fun H : Subgroup G => H.FiniteIndex) := by
  constructor
  · rintro ⟨H, hindex, hnilpotent⟩
    exact ⟨H, hnilpotent, hindex⟩
  · rintro ⟨H, hnilpotent, hindex⟩
    exact ⟨H, hindex, hnilpotent⟩

end PaperProgress

namespace PaperProgress

theorem finiteGroup_is_almostNilpotent
    {G : Type*} [Group G] [Finite G] :
    (Source_003.hf_n0010 G).1 := by
  classical
  refine ⟨(⊥ : Subgroup G), ?_, ?_⟩
  · infer_instance
  · infer_instance

end PaperProgress

namespace PaperProgress

theorem commutativeGroup_is_almostNilpotent
    {G : Type*} [CommGroup G] :
    (Source_003.hf_n0010 G).1 := by
  classical
  refine ⟨(⊤ : Subgroup G), ?_, ?_⟩
  · infer_instance
  · infer_instance

end PaperProgress

namespace PaperProgress

theorem nilpotentGroup_is_almostNilpotent
    {G : Type*} [Group G] [Group.IsNilpotent G] :
    (Source_003.hf_n0010 G).1 := by
  classical
  refine ⟨(⊤ : Subgroup G), ?_, ?_⟩
  · infer_instance
  · infer_instance

end PaperProgress
