import Mathlib

namespace PaperExtension

def node_n0024_torusConjugationLaw
    {Torus Field RootSubgroup : Type*} [Mul Field]
    (rootEmbedding : Field → RootSubgroup)
    (conjugate : Torus → RootSubgroup → RootSubgroup)
    (rootCharacter : Torus → Field) : Prop :=
  ∀ t c, conjugate t (rootEmbedding c) =
    rootEmbedding (rootCharacter t * c)

end PaperExtension

namespace PaperProgress

theorem torusConjugation_fixed_of_character_one
    {Torus Field RootSubgroup : Type*} [Monoid Field]
    (rootEmbedding : Field → RootSubgroup)
    (conjugate : Torus → RootSubgroup → RootSubgroup)
    (rootCharacter : Torus → Field)
    (hlaw : PaperExtension.node_n0024_torusConjugationLaw
      rootEmbedding conjugate rootCharacter)
    (t : Torus) (ht : rootCharacter t = 1) (c : Field) :
    conjugate t (rootEmbedding c) = rootEmbedding c := by
  change (∀ t c, conjugate t (rootEmbedding c) =
    rootEmbedding (rootCharacter t * c)) at hlaw
  rw [hlaw t c, ht, one_mul]

end PaperProgress

namespace PaperProgress

theorem rootCharacter_multiplicative
    {Torus Field RootSubgroup : Type*} [Monoid Torus] [Monoid Field]
    (rootEmbedding : Field → RootSubgroup)
    (conjugate : Torus → RootSubgroup → RootSubgroup)
    (rootCharacter : Torus → Field)
    (hlaw : PaperExtension.node_n0024_torusConjugationLaw
      rootEmbedding conjugate rootCharacter)
    (haction : ∀ t u z, conjugate (t * u) z = conjugate t (conjugate u z))
    (hinjective : Function.Injective rootEmbedding)
    (t u : Torus) :
    rootCharacter (t * u) = rootCharacter t * rootCharacter u := by
  have h := haction t u (rootEmbedding 1)
  rw [hlaw (t * u) 1, hlaw u 1] at h
  rw [hlaw t (rootCharacter u * 1)] at h
  simp only [mul_one, mul_assoc] at h
  exact hinjective h

end PaperProgress

namespace PaperProgress

def rootCharacterMonoidHom
    {Torus Field RootSubgroup : Type*} [Monoid Torus] [Monoid Field]
    (rootEmbedding : Field → RootSubgroup)
    (conjugate : Torus → RootSubgroup → RootSubgroup)
    (rootCharacter : Torus → Field)
    (hlaw : PaperExtension.node_n0024_torusConjugationLaw
      rootEmbedding conjugate rootCharacter)
    (haction : ∀ t u z, conjugate (t * u) z =
      conjugate t (conjugate u z))
    (hidentity : ∀ z, conjugate 1 z = z)
    (hinjective : Function.Injective rootEmbedding) : Torus →* Field where
  toFun := rootCharacter
  map_one' := by
    have h := hlaw 1 (1 : Field)
    rw [hidentity, mul_one] at h
    exact (hinjective h).symm
  map_mul' := by
    intro t u
    exact rootCharacter_multiplicative rootEmbedding conjugate
      rootCharacter hlaw haction hinjective t u

end PaperProgress

namespace PaperProgress

theorem torus_character_kernel_fixes_root_subgroup
    {Torus Field RootSubgroup : Type*} [Group Torus] [Monoid Field]
    (rootEmbedding : Field → RootSubgroup)
    (conjugate : Torus → RootSubgroup → RootSubgroup)
    (rootCharacter : Torus → Field)
    (hlaw : PaperExtension.node_n0024_torusConjugationLaw
      rootEmbedding conjugate rootCharacter)
    (haction : ∀ t u z, conjugate (t * u) z =
      conjugate t (conjugate u z))
    (hidentity : ∀ z, conjugate 1 z = z)
    (hinjective : Function.Injective rootEmbedding)
    (t : Torus)
    (ht : t ∈ (rootCharacterMonoidHom rootEmbedding conjugate
      rootCharacter hlaw haction hidentity hinjective).ker)
    (c : Field) :
    conjugate t (rootEmbedding c) = rootEmbedding c := by
  apply torusConjugation_fixed_of_character_one
    rootEmbedding conjugate rootCharacter hlaw t
  exact ht

end PaperProgress

namespace PaperProgress

theorem torus_character_kernel_iff_fixes_root_subgroup
    {Torus Field RootSubgroup : Type*} [Group Torus] [Monoid Field]
    (rootEmbedding : Field → RootSubgroup)
    (conjugate : Torus → RootSubgroup → RootSubgroup)
    (rootCharacter : Torus → Field)
    (hlaw : PaperExtension.node_n0024_torusConjugationLaw
      rootEmbedding conjugate rootCharacter)
    (haction : ∀ t u z, conjugate (t * u) z =
      conjugate t (conjugate u z))
    (hidentity : ∀ z, conjugate 1 z = z)
    (hinjective : Function.Injective rootEmbedding)
    (t : Torus) :
    t ∈ (rootCharacterMonoidHom rootEmbedding conjugate
      rootCharacter hlaw haction hidentity hinjective).ker ↔
      ∀ c : Field, conjugate t (rootEmbedding c) = rootEmbedding c := by
  constructor
  · intro hkernel c
    exact torus_character_kernel_fixes_root_subgroup
      rootEmbedding conjugate rootCharacter hlaw haction hidentity
      hinjective t hkernel c
  · intro hfixed
    change rootCharacter t = 1
    have hactionOne := hlaw t (1 : Field)
    rw [mul_one] at hactionOne
    exact hinjective (hactionOne.symm.trans (hfixed 1))

end PaperProgress
