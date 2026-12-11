import Mathlib

namespace Source_012

noncomputable def hf_n0026 (R u h t x₁ x₂ x₃ : ℝ) (sphereMetric : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun du dt dx₁ dx₂ dx₃ dSphere => R ^ 2 * (du ^ 2 / (h * u ^ 2) + u ^ 2 * (-h * dt ^ 2 + dx₁ ^ 2 + dx₂ ^ 2 + dx₃ ^ 2) + dSphere)

end Source_012

namespace Source_019

noncomputable def hf_n0007 (R t ρ θ : ℝ) : ℝ × ℝ × ℝ × ℝ := (
  (R ^ 2, - Real.cosh ρ ^ 2, (1 : ℝ), Real.sinh ρ ^ 2)
)

end Source_019

namespace Source_020

theorem hf_n0009 (R ρ₀ l L d : ℝ)
    (hR : R ≠ 0)
    (hgeom : Real.cosh (d / R) = Real.cosh ρ₀ * Real.cosh ρ₀ - Real.sinh ρ₀ * Real.sinh ρ₀ * Real.cos (2 * Real.pi * l / L)) :
  Real.cosh (d / R) = 1 + 2 * (Real.sinh ρ₀) ^ 2 * (Real.sin (Real.pi * l / L)) ^ 2 := by
  let x : ℝ := Real.pi * l / L
  have hcos : Real.cos (2 * x) = 1 - 2 * (Real.sin x) ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hcosh : (Real.cosh ρ₀) ^ 2 - (Real.sinh ρ₀) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq ρ₀
  have hgeom' : Real.cosh (d / R) = (Real.cosh ρ₀) ^ 2 - (Real.sinh ρ₀) ^ 2 * Real.cos (2 * x) := by
    convert hgeom using 1 <;> dsimp [x] <;> ring
  rw [hgeom', hcos]
  nlinarith [hcosh]

end Source_020

namespace Source_021

noncomputable def hf_n0013 (rPlus l r dTau dR dPhi : ℝ) : ℝ := (
  ((r ^ 2 - rPlus ^ 2) / l ^ 2) * dTau ^ 2 + (l ^ 2 / (r ^ 2 - rPlus ^ 2)) * dR ^ 2 + r ^ 2 * dPhi ^ 2
)

end Source_021

namespace PaperExtension

noncomputable def node_n0005_areaEntropy (area gravitationalConstant : ℝ) : ℝ :=
  area / (4 * gravitationalConstant)

theorem node_n0005_areaEntropy_nonneg
    (area gravitationalConstant : ℝ)
    (harea : 0 ≤ area) (hG : 0 < gravitationalConstant) :
    0 ≤ node_n0005_areaEntropy area gravitationalConstant := by
  unfold node_n0005_areaEntropy
  positivity

end PaperExtension

namespace PaperProgress

theorem areaEntropy_monotone
    {firstArea secondArea gravitationalConstant : ℝ}
    (harea : firstArea ≤ secondArea)
    (hgravity : 0 < gravitationalConstant) :
    PaperExtension.node_n0005_areaEntropy firstArea gravitationalConstant ≤
      PaperExtension.node_n0005_areaEntropy secondArea gravitationalConstant := by
  unfold PaperExtension.node_n0005_areaEntropy
  exact div_le_div_of_nonneg_right harea (by positivity)

end PaperProgress

namespace PaperProgress

theorem ads3_geodesic_length_arcosh
    (R ρ l L distance : ℝ)
    (hR : 0 < R) (hdistance : 0 ≤ distance)
    (hgeom : Real.cosh (distance / R) =
      Real.cosh ρ * Real.cosh ρ - Real.sinh ρ * Real.sinh ρ *
        Real.cos (2 * Real.pi * l / L)) :
    distance = R * Real.arcosh
      (1 + 2 * (Real.sinh ρ) ^ 2 * (Real.sin (Real.pi * l / L)) ^ 2) := by
  have hformula := Source_020.hf_n0009 R ρ l L distance
    (ne_of_gt hR) hgeom
  have hratio : 0 ≤ distance / R := div_nonneg hdistance (le_of_lt hR)
  have hinv := congrArg Real.arcosh hformula
  rw [Real.arcosh_cosh hratio] at hinv
  calc
    distance = R * (distance / R) := by field_simp [ne_of_gt hR]
    _ = R * Real.arcosh
      (1 + 2 * (Real.sinh ρ) ^ 2 * (Real.sin (Real.pi * l / L)) ^ 2) := by
        rw [hinv]

theorem ads3_entropy_centralCharge_identity
    (R G x centralCharge : ℝ)
    (hG : G ≠ 0) (hx : 0 < x)
    (hcentral : centralCharge = 3 * R / (2 * G)) :
    PaperExtension.node_n0005_areaEntropy
      (R * Real.log (x ^ 2)) G =
    centralCharge / 3 * Real.log x := by
  unfold PaperExtension.node_n0005_areaEntropy
  rw [Real.log_pow, hcentral]
  field_simp [hG]
  ring

end PaperProgress

namespace PaperProgress

theorem ads3_entanglement_entropy_from_geodesic
    (radius gravitationalConstant cutoff interval circumference distance : ℝ)
    (hradius : 0 < radius) (hdistance : 0 ≤ distance)
    (hgravity : gravitationalConstant ≠ 0)
    (hgeom : Real.cosh (distance / radius) =
      Real.cosh cutoff * Real.cosh cutoff -
        Real.sinh cutoff * Real.sinh cutoff *
          Real.cos (2 * Real.pi * interval / circumference)) :
    PaperExtension.node_n0005_areaEntropy distance gravitationalConstant =
      radius / (4 * gravitationalConstant) *
        Real.arcosh (1 + 2 * (Real.sinh cutoff) ^ 2 *
          (Real.sin (Real.pi * interval / circumference)) ^ 2) := by
  rw [ads3_geodesic_length_arcosh radius cutoff interval circumference
    distance hradius hdistance hgeom]
  unfold PaperExtension.node_n0005_areaEntropy
  ring

end PaperProgress

namespace PaperProgress

theorem areaEntropy_of_minimal_surface
    (firstArea secondArea gravitationalConstant : ℝ)
    (hgravity : 0 < gravitationalConstant) :
    PaperExtension.node_n0005_areaEntropy
      (min firstArea secondArea) gravitationalConstant =
    min (PaperExtension.node_n0005_areaEntropy firstArea gravitationalConstant)
      (PaperExtension.node_n0005_areaEntropy secondArea gravitationalConstant) := by
  by_cases h : firstArea ≤ secondArea
  · have hentropy := areaEntropy_monotone h hgravity
    simp only [min_eq_left h, min_eq_left hentropy]
  · have h' : secondArea ≤ firstArea := le_of_not_ge h
    have hentropy := areaEntropy_monotone h' hgravity
    simp only [min_eq_right h', min_eq_right hentropy]

end PaperProgress

namespace PaperProgress

theorem ads3_entanglement_entropy_central_charge_form
    (radius gravitationalConstant cutoff interval circumference distance
      centralCharge : ℝ)
    (hradius : 0 < radius) (hdistance : 0 ≤ distance)
    (hgravity : gravitationalConstant ≠ 0)
    (hcentral : centralCharge =
      3 * radius / (2 * gravitationalConstant))
    (hgeom : Real.cosh (distance / radius) =
      Real.cosh cutoff * Real.cosh cutoff -
        Real.sinh cutoff * Real.sinh cutoff *
          Real.cos (2 * Real.pi * interval / circumference)) :
    PaperExtension.node_n0005_areaEntropy distance gravitationalConstant =
      centralCharge / 6 *
        Real.arcosh (1 + 2 * (Real.sinh cutoff) ^ 2 *
          (Real.sin (Real.pi * interval / circumference)) ^ 2) := by
  rw [ads3_entanglement_entropy_from_geodesic
    radius gravitationalConstant cutoff interval circumference distance
    hradius hdistance hgravity hgeom, hcentral]
  field_simp [hgravity]
  ring

end PaperProgress


namespace PaperProgress

theorem areaEntropy_disjoint_union
    (firstArea secondArea gravitationalConstant : ℝ) :
    PaperExtension.node_n0005_areaEntropy
      (firstArea + secondArea) gravitationalConstant =
    PaperExtension.node_n0005_areaEntropy firstArea gravitationalConstant +
      PaperExtension.node_n0005_areaEntropy secondArea gravitationalConstant := by
  unfold PaperExtension.node_n0005_areaEntropy
  rw [add_div]

theorem areaEntropy_nonnegative_union
    (firstArea secondArea gravitationalConstant : ℝ)
    (hfirst : 0 ≤ firstArea) (hsecond : 0 ≤ secondArea)
    (hgravity : 0 < gravitationalConstant) :
    0 ≤ PaperExtension.node_n0005_areaEntropy
      (firstArea + secondArea) gravitationalConstant := by
  exact PaperExtension.node_n0005_areaEntropy_nonneg
    (firstArea + secondArea) gravitationalConstant
    (add_nonneg hfirst hsecond) hgravity

end PaperProgress
