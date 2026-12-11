import Mathlib

namespace PaperExtension

def node_n0001_goodReductionCriterion
    (residueCharacteristic : ℕ) (goodReduction : Prop)
    (torsionUnramified : ℕ → Prop) (tateUnramified : Prop) : Prop :=
  let primeToCharacteristic := fun m : ℕ => Nat.Coprime m residueCharacteristic
  let allTorsion := ∀ m, primeToCharacteristic m → torsionUnramified m
  let infinitelyMany := Set.Infinite
    {m : ℕ | primeToCharacteristic m ∧ torsionUnramified m}
  (goodReduction ↔ allTorsion) ∧
    (allTorsion ↔ infinitelyMany) ∧
    (infinitelyMany ↔ tateUnramified)

end PaperExtension

namespace PaperProgress

theorem goodReduction_implies_unramifiedTate
    (residueCharacteristic : ℕ) (goodReduction : Prop)
    (torsionUnramified : ℕ → Prop) (tateUnramified : Prop)
    (hcriterion : PaperExtension.node_n0001_goodReductionCriterion
      residueCharacteristic goodReduction torsionUnramified tateUnramified)
    (hgood : goodReduction) : tateUnramified := by
  rcases hcriterion with ⟨hgoodAll, hAllInfinite, hInfiniteTate⟩
  exact hInfiniteTate.mp (hAllInfinite.mp (hgoodAll.mp hgood))

end PaperProgress

namespace PaperProgress

theorem allPrimeToCharacteristicTorsion_infinitelyMany
    (residueCharacteristic : ℕ) (hpositive : 0 < residueCharacteristic)
    (torsionUnramified : ℕ → Prop)
    (hall : ∀ m, Nat.Coprime m residueCharacteristic → torsionUnramified m) :
    Set.Infinite {m : ℕ |
      Nat.Coprime m residueCharacteristic ∧ torsionUnramified m} := by
  let sequence : ℕ → ℕ := fun k => 1 + residueCharacteristic * k
  have hinjective : Function.Injective sequence := by
    intro k l hkl
    have hmul : residueCharacteristic * k = residueCharacteristic * l :=
      Nat.add_left_cancel hkl
    exact Nat.eq_of_mul_eq_mul_left hpositive hmul
  have hrange : Set.Infinite (Set.range sequence) :=
    Set.infinite_range_of_injective hinjective
  apply hrange.mono
  intro m hm
  rcases hm with ⟨k, rfl⟩
  have hcoprime : Nat.Coprime (1 + residueCharacteristic * k)
      residueCharacteristic := by
    simpa using
      (Nat.coprime_add_mul_left_left 1 residueCharacteristic k).mpr
        (by simp)
  exact ⟨hcoprime, hall _ hcoprime⟩

end PaperProgress

namespace PaperProgress

theorem goodReduction_iff_unramifiedTate
    (residueCharacteristic : ℕ) (goodReduction : Prop)
    (torsionUnramified : ℕ → Prop) (tateUnramified : Prop)
    (hcriterion : PaperExtension.node_n0001_goodReductionCriterion
      residueCharacteristic goodReduction torsionUnramified tateUnramified) :
    goodReduction ↔ tateUnramified := by
  rcases hcriterion with ⟨hgoodAll, hAllInfinite, hInfiniteTate⟩
  exact hgoodAll.trans (hAllInfinite.trans hInfiniteTate)

theorem tate_unramified_independent_of_prime
    (residueCharacteristic : ℕ) (goodReduction : Prop)
    (torsionUnramified : ℕ → Prop)
    (firstTateUnramified secondTateUnramified : Prop)
    (hfirst : PaperExtension.node_n0001_goodReductionCriterion
      residueCharacteristic goodReduction torsionUnramified firstTateUnramified)
    (hsecond : PaperExtension.node_n0001_goodReductionCriterion
      residueCharacteristic goodReduction torsionUnramified secondTateUnramified) :
    firstTateUnramified ↔ secondTateUnramified := by
  exact (goodReduction_iff_unramifiedTate _ _ _ _ hfirst).symm.trans
    (goodReduction_iff_unramifiedTate _ _ _ _ hsecond)

end PaperProgress

namespace PaperProgress

theorem badReduction_implies_ramifiedTate
    (residueCharacteristic : ℕ) (goodReduction : Prop)
    (torsionUnramified : ℕ → Prop) (tateUnramified : Prop)
    (hcriterion : PaperExtension.node_n0001_goodReductionCriterion
      residueCharacteristic goodReduction torsionUnramified tateUnramified)
    (hbad : ¬ goodReduction) : ¬ tateUnramified := by
  exact mt (goodReduction_iff_unramifiedTate
    residueCharacteristic goodReduction torsionUnramified
    tateUnramified hcriterion).mpr hbad

end PaperProgress

namespace PaperProgress

theorem ramified_coprime_torsion_forces_badReduction
    (residueCharacteristic : ℕ) (goodReduction : Prop)
    (torsionUnramified : ℕ → Prop) (tateUnramified : Prop)
    (hcriterion : PaperExtension.node_n0001_goodReductionCriterion
      residueCharacteristic goodReduction torsionUnramified tateUnramified)
    (order : ℕ) (hcoprime : Nat.Coprime order residueCharacteristic)
    (hramified : ¬ torsionUnramified order) :
    ¬ goodReduction := by
  intro hgood
  exact hramified (hcriterion.1.mp hgood order hcoprime)

theorem ramified_coprime_torsion_forces_ramifiedTate
    (residueCharacteristic : ℕ) (goodReduction : Prop)
    (torsionUnramified : ℕ → Prop) (tateUnramified : Prop)
    (hcriterion : PaperExtension.node_n0001_goodReductionCriterion
      residueCharacteristic goodReduction torsionUnramified tateUnramified)
    (order : ℕ) (hcoprime : Nat.Coprime order residueCharacteristic)
    (hramified : ¬ torsionUnramified order) :
    ¬ tateUnramified := by
  apply badReduction_implies_ramifiedTate
    residueCharacteristic goodReduction torsionUnramified
    tateUnramified hcriterion
  exact ramified_coprime_torsion_forces_badReduction
    residueCharacteristic goodReduction torsionUnramified
    tateUnramified hcriterion order hcoprime hramified

end PaperProgress
