import Mathlib

namespace PaperExtension

def node_n0002_isGammaSpace
    (contractibleAtZero : Prop)
    (segalCondition : ℕ → Prop) : Prop :=
  contractibleAtZero ∧ ∀ n, segalCondition n

end PaperExtension

namespace PaperProgress

theorem gammaSpace_segal_at
    (contractibleAtZero : Prop) (segalCondition : ℕ → Prop)
    (hgamma : PaperExtension.node_n0002_isGammaSpace
      contractibleAtZero segalCondition) (n : ℕ) :
    segalCondition n := by
  exact hgamma.2 n

end PaperProgress

namespace PaperProgress

theorem gammaSpace_conditions_product
    (firstZero secondZero : Prop)
    (firstSegal secondSegal : ℕ → Prop)
    (hfirst : PaperExtension.node_n0002_isGammaSpace firstZero firstSegal)
    (hsecond : PaperExtension.node_n0002_isGammaSpace secondZero secondSegal) :
    PaperExtension.node_n0002_isGammaSpace
      (firstZero ∧ secondZero)
      (fun n => firstSegal n ∧ secondSegal n) := by
  exact ⟨⟨hfirst.1, hsecond.1⟩,
    fun n => ⟨hfirst.2 n, hsecond.2 n⟩⟩

end PaperProgress

namespace PaperProgress

structure GammaMap (S T : Type*) where
  image : S → Set T
  disjoint : ∀ a b t, t ∈ image a → t ∈ image b → a = b

namespace GammaMap

theorem eq_of_image_eq {S T : Type*} {f g : GammaMap S T}
    (h : f.image = g.image) : f = g := by
  cases f with
  | mk fi fd =>
    cases g with
    | mk gi gd =>
      cases h
      rfl

def identity (S : Type*) : GammaMap S S where
  image := fun a => {a}
  disjoint := by
    intro a b t ha hb
    exact ha.symm.trans hb

def compose {S T U : Type*} (first : GammaMap S T)
    (second : GammaMap T U) : GammaMap S U where
  image := fun a => {u | ∃ t, t ∈ first.image a ∧ u ∈ second.image t}
  disjoint := by
    intro a b u ha hb
    rcases ha with ⟨t, hta, htu⟩
    rcases hb with ⟨v, hvb, hvu⟩
    have htv : t = v := second.disjoint t v u htu hvu
    exact first.disjoint a b t hta (htv ▸ hvb)

theorem compose_identity {S T : Type*} (f : GammaMap S T) :
    compose f (identity T) = f := by
  cases f with
  | mk image disjoint =>
    apply eq_of_image_eq
    funext a
    ext t
    simp [compose, identity]

theorem identity_compose {S T : Type*} (f : GammaMap S T) :
    compose (identity S) f = f := by
  cases f with
  | mk image disjoint =>
    apply eq_of_image_eq
    funext a
    ext t
    simp [compose, identity]

theorem compose_assoc {S T U V : Type*}
    (f : GammaMap S T) (g : GammaMap T U) (h : GammaMap U V) :
    compose (compose f g) h = compose f (compose g h) := by
  apply eq_of_image_eq
  funext a
  ext v
  simp only [compose, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, ⟨t, hta, hgu⟩, huv⟩
    exact ⟨t, hta, u, hgu, huv⟩
  · rintro ⟨t, hta, u, hgu, huv⟩
    exact ⟨u, ⟨t, hta, hgu⟩, huv⟩

end GammaMap
end PaperProgress

namespace PaperProgress

universe u

structure GammaObject where
  carrier : Type u
  finite : Fintype carrier

instance (object : GammaObject) : Fintype object.carrier := object.finite

instance : CategoryTheory.Category GammaObject where
  Hom first second := GammaMap first.carrier second.carrier
  id object := GammaMap.identity object.carrier
  comp first second := GammaMap.compose first second
  id_comp := by
    intro first second morphism
    exact GammaMap.identity_compose morphism
  comp_id := by
    intro first second morphism
    exact GammaMap.compose_identity morphism
  assoc := by
    intro first second third fourth morphism next final
    exact GammaMap.compose_assoc morphism next final

end PaperProgress

namespace PaperProgress.GammaMap

noncomputable def toPartial {S T : Type*}
    (map : GammaMap S T) (target : T) : Option S := by
  classical
  exact if h : ∃ source, target ∈ map.image source then
    some (Classical.choose h) else none

def ofPartial {S T : Type*}
    (choice : T → Option S) : GammaMap S T where
  image := fun source => {target | choice target = some source}
  disjoint := by
    intro first second target hfirst hsecond
    exact Option.some.inj (hfirst.symm.trans hsecond)

theorem toPartial_eq_some_iff {S T : Type*}
    (map : GammaMap S T) (target : T) (source : S) :
    toPartial map target = some source ↔ target ∈ map.image source := by
  constructor
  · intro hvalue
    unfold toPartial at hvalue
    split_ifs at hvalue with hexistence
    · have hchosen := Classical.choose_spec hexistence
      have heq := Option.some.inj hvalue
      simpa [heq] using hchosen
  · intro hmember
    unfold toPartial
    split_ifs with hexistence
    · have hchosen := Classical.choose_spec hexistence
      have heq := map.disjoint _ _ target hchosen hmember
      simp [heq]
    · exact False.elim (hexistence ⟨source, hmember⟩)

theorem ofPartial_toPartial {S T : Type*}
    (map : GammaMap S T) :
    ofPartial (toPartial map) = map := by
  apply eq_of_image_eq
  funext source
  ext target
  exact toPartial_eq_some_iff map target source

theorem toPartial_ofPartial {S T : Type*}
    (choice : T → Option S) :
    toPartial (ofPartial choice) = choice := by
  funext target
  cases hvalue : choice target with
  | none =>
    cases hother : toPartial (ofPartial choice) target with
    | none => rfl
    | some source =>
      have hmember := (toPartial_eq_some_iff
        (ofPartial choice) target source).mp hother
      simp [ofPartial, hvalue] at hmember
  | some source =>
    apply (toPartial_eq_some_iff (ofPartial choice) target source).mpr
    simpa [ofPartial] using hvalue

noncomputable def equivalenceWithPartialFunctions
    (S T : Type*) : GammaMap S T ≃ (T → Option S) where
  toFun := toPartial
  invFun := ofPartial
  left_inv := ofPartial_toPartial
  right_inv := toPartial_ofPartial

end PaperProgress.GammaMap

namespace PaperProgress.GammaMap

theorem toPartial_identity
    {S : Type*} (target : S) :
    toPartial (identity S) target = some target := by
  apply (toPartial_eq_some_iff (identity S) target target).2
  simp [identity]

theorem ofPartial_identity
    {S : Type*} :
    ofPartial (fun target : S => some target) = identity S := by
  apply eq_of_image_eq
  funext source
  ext target
  simp [ofPartial, identity]

end PaperProgress.GammaMap

namespace PaperProgress.GammaMap

theorem toPartial_compose
    {S T U : Type*} (first : GammaMap S T)
    (second : GammaMap T U) (target : U) :
    toPartial (compose first second) target =
      (toPartial second target).bind (toPartial first) := by
  cases hsecond : toPartial second target with
  | none =>
      cases hcombined : toPartial (compose first second) target with
      | none => simp [hsecond]
      | some source =>
          have hmember := (toPartial_eq_some_iff
            (compose first second) target source).mp hcombined
          rcases hmember with ⟨middle, _, htarget⟩
          have hfound : toPartial second target = some middle :=
            (toPartial_eq_some_iff second target middle).mpr htarget
          rw [hsecond] at hfound
          contradiction
  | some middle =>
      cases hfirst : toPartial first middle with
      | none =>
          cases hcombined : toPartial (compose first second) target with
          | none => simp [hsecond, hfirst]
          | some source =>
              have hmember := (toPartial_eq_some_iff
                (compose first second) target source).mp hcombined
              rcases hmember with ⟨witness, hwitness, htarget⟩
              have heq : toPartial second target = some witness :=
                (toPartial_eq_some_iff second target witness).mpr htarget
              rw [hsecond] at heq
              have hw : witness = middle := Option.some.inj heq.symm
              subst witness
              have hfound : toPartial first middle = some source :=
                (toPartial_eq_some_iff first middle source).mpr hwitness
              rw [hfirst] at hfound
              contradiction
      | some source =>
          have hsource : middle ∈ first.image source :=
            (toPartial_eq_some_iff first middle source).mp hfirst
          have htarget : target ∈ second.image middle :=
            (toPartial_eq_some_iff second target middle).mp hsecond
          have hcombined : toPartial (compose first second) target =
              some source :=
            (toPartial_eq_some_iff
              (compose first second) target source).mpr
                ⟨middle, hsource, htarget⟩
          simpa [hsecond, hfirst] using hcombined

end PaperProgress.GammaMap
