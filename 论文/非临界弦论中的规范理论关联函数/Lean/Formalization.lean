import Mathlib

namespace Source_001

noncomputable def hf_n0011 (R ϕ : ℝ) : ℝ :=
  R * Real.exp (-ϕ / R)

end Source_001

namespace Source_005

noncomputable def hf_n0022 (φ O : (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ x : (Fin 4 → ℝ), φ x * O x

end Source_005

namespace Source_006

noncomputable def hf_n0025 (φ : ℝ → ℝ) (z R : ℝ) : ℝ :=
  φ z * z⁻¹ ^ 3 * deriv φ z

end Source_006

namespace Source_018

noncomputable def hf_n0033 (R κ ℓ : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ := (
  (Real.pi ^ 3 * R ^ 8 / (4 * κ ^ 2)) * ∫ x : ℝ, ∫ z : ℝ, (1 / z ^ 3) * ((deriv (fun w => φ x 0 0 w) z) ^ 2 + (deriv (fun w => φ w 0 0 z) x) ^ 2 + ℓ * (ℓ + 4) * z ^ 2 * φ x 0 0 z ^ 2)
)

end Source_018

namespace PaperExtension

noncomputable def node_n0011_radialCoordinate
    (radius field : ℝ) : ℝ :=
  radius * Real.exp (-field / radius)

end PaperExtension

namespace PaperProgress

theorem radialCoordinate_pos
    {radius field : ℝ} (hradius : 0 < radius) :
    0 < PaperExtension.node_n0011_radialCoordinate radius field := by
  unfold PaperExtension.node_n0011_radialCoordinate
  exact mul_pos hradius (Real.exp_pos _)

end PaperProgress

namespace PaperProgress

theorem radialCoordinate_antitone_in_field
    {radius firstField secondField : ℝ}
    (hradius : 0 < radius) (hfield : firstField ≤ secondField) :
    PaperExtension.node_n0011_radialCoordinate radius secondField ≤
      PaperExtension.node_n0011_radialCoordinate radius firstField := by
  unfold PaperExtension.node_n0011_radialCoordinate
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hradius)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg hfield) (le_of_lt hradius)

end PaperProgress

namespace PaperProgress

noncomputable def massiveDimension (massRadius : ℝ) : ℝ :=
  2 + Real.sqrt (4 + massRadius ^ 2)

theorem massiveDimension_ge_massRadius
    {massRadius : ℝ} (hpositive : 0 ≤ massRadius) :
    2 + massRadius ≤ massiveDimension massRadius := by
  unfold massiveDimension
  have harg : 0 ≤ 4 + massRadius ^ 2 := by positivity
  have hsquare : (Real.sqrt (4 + massRadius ^ 2)) ^ 2 =
      4 + massRadius ^ 2 := Real.sq_sqrt harg
  have hsqrt : 0 ≤ Real.sqrt (4 + massRadius ^ 2) := Real.sqrt_nonneg _
  nlinarith

theorem massiveDimension_unbounded :
    ∀ bound : ℝ, ∃ massRadius : ℝ,
      0 ≤ massRadius ∧ bound ≤ massiveDimension massRadius := by
  intro bound
  refine ⟨max 0 bound, le_max_left _ _, ?_⟩
  have hbound : bound ≤ max 0 bound := le_max_right _ _
  have hgrowth := massiveDimension_ge_massRadius (le_max_left (0 : ℝ) bound)
  linarith

end PaperProgress

namespace PaperProgress

theorem massiveDimension_unbounded_at_fixed_radius
    {radius : ℝ} (hradius : 0 < radius) :
    ∀ bound : ℝ, ∃ mass : ℝ,
      0 ≤ mass ∧ bound ≤ massiveDimension (mass * radius) := by
  intro bound
  let target := max 0 bound
  refine ⟨target / radius, ?_, ?_⟩
  · exact div_nonneg (le_max_left _ _) (le_of_lt hradius)
  · have hproduct : target / radius * radius = target := by
      field_simp
    rw [hproduct]
    have htarget : 0 ≤ target := le_max_left _ _
    have hbound : bound ≤ target := le_max_right _ _
    have hgrowth := massiveDimension_ge_massRadius htarget
    linarith

end PaperProgress

open scoped Topology BigOperators

namespace GKP
namespace Radial

noncomputable def actionDensity (k lam2 : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1/z^3) * ((deriv f z)^2 + k^2 * (f z)^2 + lam2 * (f z)^2 / z^2)

noncomputable def radialEL (k lam2 : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  z^3 * deriv (fun w : ℝ => (1/w^3) * deriv f w) z - k^2 * f z - lam2 * f z / z^2

lemma deriv_inv_cube (z : ℝ) (hz : z ≠ 0) : deriv (fun w : ℝ => 1/w^3) z = -3/z^4 := by
  have h : (fun w : ℝ => 1/w^3) = fun w : ℝ => w^(-3:ℤ) := by
    ext w; rw [zpow_neg]; simp [one_div]
  rw [h, deriv_zpow]
  norm_num
  field_simp

lemma differentiableAt_inv_cube (z : ℝ) (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w : ℝ => 1/w^3) z := by
  have h : (fun w : ℝ => 1/w^3) = fun w : ℝ => w^(-3:ℤ) := by
    ext w; rw [zpow_neg]; simp [one_div]
  rw [h]
  exact (differentiableAt_id : DifferentiableAt ℝ (fun w : ℝ => w) z).zpow (Or.inl hz)

lemma operator_eq (f : ℝ → ℝ) {z : ℝ} (hz : z ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv f) z) :
    z^3 * deriv (fun w : ℝ => (1/w^3) * deriv f w) z
      = deriv (deriv f) z - 3/z * deriv f z := by
  have hD : deriv (fun w : ℝ => (1/w^3) * deriv f w) z
      = -3/z^4 * deriv f z + (1/z^3) * deriv (deriv f) z := by
    rw [show (fun w : ℝ => (1/w^3) * deriv f w) = (fun w : ℝ => 1/w^3) * deriv f from rfl]
    rw [deriv_mul (differentiableAt_inv_cube z hz) hf', deriv_inv_cube z hz]
  rw [hD]
  field_simp
  ring

theorem radialEL_eq (k lam2 : ℝ) (f : ℝ → ℝ) {z : ℝ} (hz : z ≠ 0)
    (hf' : DifferentiableAt ℝ (deriv f) z) :
    radialEL k lam2 f z
      = deriv (deriv f) z - 3/z * deriv f z - k^2 * f z - lam2 * f z / z^2 := by
  unfold radialEL
  rw [operator_eq f hz hf']

theorem actionDensity_eq (k lam2 : ℝ) (f : ℝ → ℝ) {z : ℝ} (hz : z ≠ 0)
    (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ (deriv f) z) :
    actionDensity k lam2 f z
      = -(f z) * (1/z^3) * radialEL k lam2 f z
        + deriv (fun w : ℝ => f w * (1/w^3) * deriv f w) z := by
  unfold actionDensity radialEL
  have hg : DifferentiableAt ℝ (fun w : ℝ => f w * (1/w^3)) z :=
    hf.mul (differentiableAt_inv_cube z hz)
  have hg' : deriv (fun w : ℝ => f w * (1/w^3)) z
      = deriv f z * (1/z^3) + f z * (-3/z^4) := by
    rw [show (fun w : ℝ => f w * (1/w^3)) = f * (fun w : ℝ => 1/w^3) from rfl]
    rw [deriv_mul hf (differentiableAt_inv_cube z hz), deriv_inv_cube z hz]
  have h2 : deriv (fun w : ℝ => f w * (1/w^3) * deriv f w) z
      = (deriv f z * (1/z^3) + f z * (-3/z^4)) * deriv f z
        + (f z * (1/z^3)) * deriv (deriv f) z := by
    rw [show (fun w : ℝ => f w * (1/w^3) * deriv f w)
          = (fun w : ℝ => f w * (1/w^3)) * deriv f from rfl]
    rw [deriv_mul hg hf', hg']
  have hD : deriv (fun w : ℝ => (1/w^3) * deriv f w) z
      = -3/z^4 * deriv f z + (1/z^3) * deriv (deriv f) z := by
    rw [show (fun w : ℝ => (1/w^3) * deriv f w) = (fun w : ℝ => 1/w^3) * deriv f from rfl]
    rw [deriv_mul (differentiableAt_inv_cube z hz) hf', deriv_inv_cube z hz]
  rw [h2, hD]
  field_simp
  ring

theorem actionDensity_eq_deriv_of_solution (k lam2 : ℝ) (f : ℝ → ℝ) {z : ℝ}
    (hz : z ≠ 0) (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ (deriv f) z)
    (hsol : ∀ w, radialEL k lam2 f w = 0) :
    actionDensity k lam2 f z
      = deriv (fun w : ℝ => f w * (1/w^3) * deriv f w) z := by
  rw [actionDensity_eq k lam2 f hz hf hf', hsol z]
  ring

open Real in

theorem indicial (α k lam2 : ℝ) {z : ℝ} (hz : 0 < z) :
    radialEL k lam2 (fun w : ℝ => w^α) z
      = (α^2 - 4*α - lam2) * z^(α-2) - k^2 * z^α := by
  have hzf : DifferentiableAt ℝ (fun w : ℝ => w^α) z :=
    Real.differentiableAt_rpow_const_of_ne α hz.ne'
  have hzf' : DifferentiableAt ℝ (deriv (fun w : ℝ => w^α)) z := by
    rw [Real.deriv_rpow_const']
    exact (Real.differentiableAt_rpow_const_of_ne (α - 1) hz.ne').const_mul α
  rw [radialEL_eq k lam2 _ hz.ne' hzf']
  have hval : deriv (fun w : ℝ => w^α) z = α * z^(α-1) := Real.deriv_rpow_const z α
  have hval2 : deriv (deriv (fun w : ℝ => w^α)) z = α * (α-1) * z^(α-2) := by
    rw [Real.deriv_rpow_const']
    rw [deriv_const_mul_field (u := α)]
    rw [Real.deriv_rpow_const]
    ring
  simp only [hval, hval2]
  have h1 : z^(α-2) * z = z^(α-1) := by
    rw [← Real.rpow_add_one hz.ne' (α-2)]
    congr 1
    ring
  have h2 : z^α = z^(α-2) * z^2 := by
    have h := Real.rpow_add hz (α-2) (2:ℝ)
    rw [show α - 2 + 2 = α by ring] at h
    rw [Real.rpow_two] at h
    exact h
  rw [← h1, h2]
  field_simp
  ring_nf

end Radial
end GKP

namespace GKP
namespace Correlator

noncomputable def quadraticKernel (c a b : ℝ) : ℝ := c * a * b

theorem mixed_deriv_quadratic (c a b : ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => quadraticKernel c s t) a) b = c := by
  have h : (fun t : ℝ => deriv (fun s : ℝ => quadraticKernel c s t) a) = fun t => c*t := by
    funext t
    unfold quadraticKernel
    have h1 : (fun s : ℝ => c*s*t) = fun s => (c*t)*s := by ext s; ring
    rw [h1, deriv_const_mul_id]
  rw [h, deriv_const_mul_id]

theorem twoPoint_from_action (N F a b : ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ =>
        quadraticKernel (N^2/(16*Real.pi^2)*F) s t) a) b
      = N^2/(16*Real.pi^2)*F := by
  exact mixed_deriv_quadratic _ _ _

noncomputable def fluxAt (f : ℝ → ℝ) (R : ℝ) : ℝ :=
  f R * (1/R^3) * deriv f R

noncomputable def logFluxAt (f : ℝ → ℝ) (R : ℝ) : ℝ :=
  (1/R^3) * deriv (fun z : ℝ => Real.log (f z)) R

theorem flux_eq_logFlux (f : ℝ → ℝ) {R : ℝ} (hR : R ≠ 0)
    (hf : DifferentiableAt ℝ f R) (hne : f R ≠ 0) (h1 : f R = 1) :
    fluxAt f R = logFluxAt f R := by
  unfold fluxAt logFluxAt
  rw [deriv.log hf hne, h1]
  field_simp

noncomputable def twoPointPosition (N : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  N^2 / ((∑ i : Fin 4, (x i)^2))^4

theorem twoPointPosition_scale (N : ℝ) (x : Fin 4 → ℝ) (lam : ℝ) (hlam : lam ≠ 0) :
    twoPointPosition N (fun i => lam * x i) = (lam^8)⁻¹ * twoPointPosition N x := by
  unfold twoPointPosition
  have hsum : (∑ i : Fin 4, (lam * x i)^2) = lam^2 * (∑ i : Fin 4, (x i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum]
  by_cases h : (∑ i : Fin 4, (x i)^2) = 0
  · simp [h]
  · field_simp

end Correlator
end GKP

open Filter
open scoped Topology

namespace GKP
namespace Geometry

noncomputable def aOfPhi (R φ : ℝ) : ℝ := Real.exp (φ / R)

theorem aOfPhi_tendsto_zero (R : ℝ) (hR : 0 < R) :
    Tendsto (fun φ : ℝ => aOfPhi R φ) atBot (𝓝 0) := by
  have hdiv : Tendsto (fun φ : ℝ => φ / R) atBot atBot :=
    Tendsto.atBot_div_const hR (tendsto_id : Tendsto (fun φ : ℝ => φ) atBot atBot)
  have h : Tendsto (fun φ : ℝ => Real.exp (φ / R)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hdiv
  exact h

noncomputable def fD3 (R r : ℝ) : ℝ := 1 + R^4 / r^4

noncomputable def T3 (κ : ℝ) : ℝ := Real.sqrt Real.pi / κ

noncomputable def R4 (N T3 : ℝ) : ℝ := N / (2 * Real.pi^2 * T3)

noncomputable def timeFactor (R r : ℝ) : ℝ := (Real.sqrt (fD3 R r))⁻¹

noncomputable def radialFactor (R r : ℝ) : ℝ := Real.sqrt (fD3 R r)

theorem fD3_of_z {R z : ℝ} (hR : R ≠ 0) (hz : z ≠ 0) :
    fD3 R (R^2 / z) = 1 + z^4 / R^4 := by
  unfold fD3
  field_simp

noncomputable def corr (R z : ℝ) : ℝ := Real.sqrt (1 + R^4 / z^4)

theorem corr_eq {R z : ℝ} (hR : 0 < R) (hz : 0 < z) :
    corr R z = (R^2 / z^2) * Real.sqrt (1 + z^4 / R^4) := by
  unfold corr
  rw [show 1 + R^4 / z^4 = (R^4 / z^4) * (1 + z^4 / R^4) by field_simp; ring]
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ R^4 / z^4)]
  have hz4 : Real.sqrt (R^4 / z^4) = R^2 / z^2 := by
    rw [show R^4 / z^4 = (R^2 / z^2)^2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  rw [hz4]

theorem timeFactor_of_z {R z : ℝ} (hR : 0 < R) (hz : 0 < z) :
    timeFactor R (R^2 / z) = (R^2 / z^2) / corr R z := by
  unfold timeFactor
  rw [fD3_of_z hR.ne' hz.ne', corr_eq hR hz]
  have hR2 : R^2 / z^2 ≠ 0 := by positivity
  have hs : Real.sqrt (1 + z^4 / R^4) ≠ 0 := by positivity
  field_simp

theorem radialFactor_of_z {R z : ℝ} (hR : 0 < R) (hz : 0 < z) :
    radialFactor R (R^2 / z) * (R^4 / z^4) = (R^2 / z^2) * corr R z := by
  unfold radialFactor
  rw [fD3_of_z hR.ne' hz.ne', corr_eq hR hz]
  field_simp

theorem sphereFactor_of_z {R z : ℝ} (hR : 0 < R) (hz : 0 < z) :
    radialFactor R (R^2 / z) * (R^2 / z)^2 = R^2 * corr R z := by
  unfold radialFactor
  rw [fD3_of_z hR.ne' hz.ne', corr_eq hR hz]
  field_simp

theorem corr_tendsto_one (R : ℝ) :
    Tendsto (fun z : ℝ => corr R z) atTop (𝓝 1) := by
  have hinv : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hpow : Tendsto (fun z : ℝ => (z⁻¹)^4) atTop (𝓝 0) := by
    have := hinv.pow 4
    simpa using this
  have hmul : Tendsto (fun z : ℝ => R^4 * (z⁻¹)^4) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hpow
  have harg : Tendsto (fun z : ℝ => 1 + R^4 * (z⁻¹)^4) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hmul
  have harg' : Tendsto (fun z : ℝ => 1 + R^4 / z^4) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv, inv_pow] using harg
  have hsqrt : Tendsto (fun z : ℝ => Real.sqrt (1 + R^4 / z^4)) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp harg'
  simpa [corr, Real.sqrt_one] using hsqrt

end Geometry
end GKP

open scoped Topology

namespace GKP
namespace Basic

noncomputable def zOfPhi (R φ : ℝ) : ℝ := R * Real.exp (-φ / R)

noncomputable def phiOfZ (R z : ℝ) : ℝ := -R * Real.log (z / R)

theorem zOfPhi_pos {R φ : ℝ} (hR : 0 < R) : 0 < zOfPhi R φ := by
  unfold zOfPhi; positivity

theorem phiOfZ_zOfPhi {R φ : ℝ} (hR : 0 < R) : phiOfZ R (zOfPhi R φ) = φ := by
  unfold phiOfZ zOfPhi
  rw [mul_div_cancel_left₀ _ hR.ne', Real.log_exp]
  field_simp

theorem zOfPhi_phiOfZ {R z : ℝ} (hR : 0 < R) (hz : 0 < z) : zOfPhi R (phiOfZ R z) = z := by
  unfold phiOfZ zOfPhi
  have hlog : Real.log (z / R) = Real.log z - Real.log R := Real.log_div hz.ne' hR.ne'
  rw [hlog]
  have hφ : -(-R * (Real.log z - Real.log R)) / R = Real.log z - Real.log R := by
    field_simp
  rw [hφ, Real.exp_sub, Real.exp_log hz, Real.exp_log hR]
  field_simp

theorem deriv_zOfPhi {R φ : ℝ} (hR : 0 < R) :
    deriv (fun φ : ℝ => zOfPhi R φ) φ = -(zOfPhi R φ) / R := by
  unfold zOfPhi
  have hneg : deriv (fun φ : ℝ => -φ / R) φ = -1 / R := by
    have h : (fun φ : ℝ => -φ / R) = (fun φ : ℝ => (-1 / R) * φ) := by
      ext φ; field_simp
    rw [h, deriv_const_mul_id]
  rw [deriv_const_mul_field (u := R)]
  rw [deriv_exp (f := fun φ : ℝ => -φ / R) (by fun_prop)]
  rw [hneg]
  field_simp

end Basic
end GKP

open scoped BigOperators

namespace GKP
namespace Tensor

abbrev Idx := Fin 4

noncomputable def delta (i j : Idx) : ℝ := if i = j then 1 else 0

lemma delta_comm (i j : Idx) : delta i j = delta j i := by
  unfold delta
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

noncomputable def Xtensor (L2 : ℝ) (D4 : Idx → Idx → Idx → Idx → ℝ)
    (D2L : Idx → Idx → ℝ) (α β γ δ : Idx) : ℝ :=
  2 * L2 * delta α β * delta γ δ
    - 3 * L2 * (delta α γ * delta β δ + delta α δ * delta β γ)
    - 4 * D4 α β γ δ
    - 2 * (D2L α β * delta γ δ + D2L α γ * delta β δ + D2L α δ * delta β γ
           + D2L β γ * delta α δ + D2L β δ * delta α γ + D2L γ δ * delta α β)

theorem Xtensor_symm_12 (L2 : ℝ) (D4 : Idx → Idx → Idx → Idx → ℝ)
    (D2L : Idx → Idx → ℝ)
    (hD4 : ∀ a b c d, D4 a b c d = D4 b a c d) (hD2 : ∀ a b, D2L a b = D2L b a)
    (α β γ δ : Idx) : Xtensor L2 D4 D2L α β γ δ = Xtensor L2 D4 D2L β α γ δ := by
  unfold Xtensor
  simp only [hD4, hD2, delta_comm]
  ring

theorem Xtensor_symm_34 (L2 : ℝ) (D4 : Idx → Idx → Idx → Idx → ℝ)
    (D2L : Idx → Idx → ℝ)
    (hD4 : ∀ a b c d, D4 a b c d = D4 a b d c) (hD2 : ∀ a b, D2L a b = D2L b a)
    (α β γ δ : Idx) : Xtensor L2 D4 D2L α β γ δ = Xtensor L2 D4 D2L α β δ γ := by
  unfold Xtensor
  simp only [hD4, hD2, delta_comm]
  ring

theorem Xtensor_symm_pair (L2 : ℝ) (D4 : Idx → Idx → Idx → Idx → ℝ)
    (D2L : Idx → Idx → ℝ)
    (hD4 : ∀ a b c d, D4 a b c d = D4 c d a b) (hD2 : ∀ a b, D2L a b = D2L b a)
    (α β γ δ : Idx) : Xtensor L2 D4 D2L α β γ δ = Xtensor L2 D4 D2L γ δ α β := by
  unfold Xtensor
  simp only [hD4, hD2, delta_comm]
  ring

noncomputable def linearCoupling (h T : Idx → Idx → ℝ) : ℝ :=
  (1/2) * ∑ μ : Idx, ∑ ν : Idx, h μ ν * T μ ν

noncomputable def stressTwoPoint (c : ℝ) (Xval : ℝ) : ℝ := c / (48 * Real.pi^4) * Xval

noncomputable def centralCharge (N : ℝ) : ℝ := N^2 / 4

noncomputable def gravitonMomentumTwoPoint (N k R : ℝ) : ℝ :=
  -(N^2 / (64 * Real.pi^2)) * k^4 * Real.log (k^2 * R^2)

theorem centralCharge_eq (N : ℝ) : centralCharge N = N^2 / 4 := rfl

theorem linearCoupling_comm (h T : Idx → Idx → ℝ) (hh : ∀ i j, h i j = h j i)
    (hT : ∀ i j, T i j = T j i) :
    linearCoupling h T = linearCoupling T h := by
  unfold linearCoupling
  congr 1
  refine Finset.sum_congr rfl ?_
  intro μ _
  refine Finset.sum_congr rfl ?_
  intro ν _
  rw [hh, hT]
  ring

end Tensor
end GKP

open Filter
open scoped Topology

namespace GKP
namespace RadialTransform

noncomputable def zOfR (R r : ℝ) : ℝ := R^2 / r

lemma deriv_zOfR (R r : ℝ) : deriv (zOfR R) r = -(R^2 / r^2) := by
  unfold zOfR
  rw [deriv_const_div_id]
  ring

lemma differentiableAt_zOfR (R r : ℝ) (hr : r ≠ 0) : DifferentiableAt ℝ (zOfR R) r := by
  unfold zOfR
  exact (differentiableAt_const (R^2)).div differentiableAt_id (by simpa using hr)

lemma deriv_comp_zOfR (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ) {R r : ℝ} (hr : r ≠ 0) :
    deriv (fun r => ψ (zOfR R r)) r = deriv ψ (zOfR R r) * (-(R^2 / r^2)) := by
  have hd : DifferentiableAt ℝ (zOfR R) r := differentiableAt_zOfR R r hr
  change deriv (ψ ∘ zOfR R) r = deriv ψ (zOfR R r) * (-(R^2 / r^2))
  rw [deriv_comp (h₂ := ψ) (h := zOfR R) (x := r) (hψ _) hd, deriv_zOfR]

lemma deriv2_comp_zOfR (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ)) {R r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (fun r => ψ (zOfR R r))) r
      = deriv (deriv ψ) (zOfR R r) * (-(R^2 / r^2))^2
        + deriv ψ (zOfR R r) * deriv (fun s : ℝ => -(R^2 / s^2)) r := by
  have hloc : deriv (fun s => ψ (zOfR R s)) =ᶠ[𝓝 r]
      (fun s => deriv ψ (zOfR R s) * (-(R^2 / s^2))) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs
    exact deriv_comp_zOfR ψ hψ hs
  rw [hloc.deriv_eq]
  have h1 : DifferentiableAt ℝ (fun s => deriv ψ (zOfR R s)) r :=
    DifferentiableAt.comp (f := zOfR R) (x := r) (hψ' (zOfR R r))
      (differentiableAt_zOfR R r hr)
  have h3 : DifferentiableAt ℝ (fun s : ℝ => R^2 / s^2) r :=
    (differentiableAt_const (R^2)).div (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s^2) r)
      (pow_ne_zero 2 hr)
  have h2 : DifferentiableAt ℝ (fun s : ℝ => -(R^2 / s^2)) r := h3.neg
  change deriv ((fun s => deriv ψ (zOfR R s)) * (fun s => -(R^2 / s^2))) r = _
  rw [deriv_mul h1 h2]
  have hdf : deriv (fun s => deriv ψ (zOfR R s)) r
      = deriv (deriv ψ) (zOfR R r) * deriv (zOfR R) r := by
    change deriv (deriv ψ ∘ zOfR R) r = deriv (deriv ψ) (zOfR R r) * deriv (zOfR R) r
    exact deriv_comp (h₂ := deriv ψ) (h := zOfR R) (x := r) (hψ' (zOfR R r))
      (differentiableAt_zOfR R r hr)
  rw [hdf, deriv_zOfR]
  ring

lemma deriv_neg_const_div_sq (R r : ℝ) (hr : r ≠ 0) :
    deriv (fun s : ℝ => -(R^2 / s^2)) r = 2*R^2/r^3 := by
  have hfun : (fun s : ℝ => -(R^2 / s^2)) = fun s : ℝ => (-R^2) * (s^(-2:ℤ)) := by
    ext s
    rw [zpow_neg]
    simp [div_eq_mul_inv]
  rw [hfun, deriv_const_mul_field (u := -R^2), deriv_zpow]
  norm_num
  field_simp

theorem operator_transform (ψ : ℝ → ℝ) (hψ : Differentiable ℝ ψ)
    (hψ' : Differentiable ℝ (deriv ψ)) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    deriv (deriv (fun r => ψ (zOfR R r))) r
        + (5/r) * deriv (fun r => ψ (zOfR R r)) r
      = (zOfR R r)^4 / R^4
          * (deriv (deriv ψ) (zOfR R r) - (3 / zOfR R r) * deriv ψ (zOfR R r)) := by
  rw [deriv2_comp_zOfR ψ hψ hψ' hr.ne',
    deriv_comp_zOfR ψ hψ hr.ne', deriv_neg_const_div_sq R r hr.ne']
  have hz : zOfR R r = R^2 / r := rfl
  rw [hz]
  have hRr : R ≠ 0 := hR.ne'
  have hrr : r ≠ 0 := hr.ne'
  field_simp
  ring

theorem throat_coeff_k (R : ℝ) (hR : R ≠ 0) :
    Tendsto (fun z : ℝ => (R^4 / z^4) * (1 + z^4 / R^4)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h4 : Tendsto (fun z : ℝ => (z⁻¹)^4) atTop (𝓝 0) := by
    have := hinv.pow 4
    simpa using this
  have hmul : Tendsto (fun z : ℝ => R^4 * (z⁻¹)^4) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h4
  have heq : (fun z : ℝ => (R^4 / z^4) * (1 + z^4 / R^4)) =ᶠ[atTop]
      (fun z : ℝ => 1 + R^4 * (z⁻¹)^4) := by
    filter_upwards [Filter.eventually_ne_atTop (0:ℝ)] with z hz
    field_simp
    ring
  have hlim : Tendsto (fun z : ℝ => 1 + R^4 * (z⁻¹)^4) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hmul
  have := hlim.congr' heq.symm
  simpa using this

theorem throat_coeff_m (R : ℝ) (hR : 0 < R) :
    Tendsto (fun z : ℝ => (R^2 / z^2) * Real.sqrt (1 + z^4 / R^4)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h4 : Tendsto (fun z : ℝ => (z⁻¹)^4) atTop (𝓝 0) := by
    have := hinv.pow 4
    simpa using this
  have hmul : Tendsto (fun z : ℝ => R^4 * (z⁻¹)^4) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h4
  have harg : Tendsto (fun z : ℝ => 1 + R^4 * (z⁻¹)^4) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hmul
  have hsqrt : Tendsto (fun z : ℝ => Real.sqrt (1 + R^4 * (z⁻¹)^4)) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp harg
  have hsqrt1 : Tendsto (fun z : ℝ => Real.sqrt (1 + R^4 * (z⁻¹)^4)) atTop (𝓝 1) := by
    simpa using hsqrt
  have heq : (fun z : ℝ => (R^2 / z^2) * Real.sqrt (1 + z^4 / R^4)) =ᶠ[atTop]
      (fun z : ℝ => Real.sqrt (1 + R^4 * (z⁻¹)^4)) := by
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with z hz
    have h1 : Real.sqrt (1 + R^4 / z^4) = (R^2 / z^2) * Real.sqrt (1 + z^4 / R^4) := by
      rw [show 1 + R^4 / z^4 = (R^2 / z^2)^2 * (1 + z^4 / R^4) by field_simp; ring]
      rw [Real.sqrt_mul (by positivity)]
      have hsq2 : Real.sqrt ((R^2 / z^2)^2) = R^2 / z^2 := Real.sqrt_sq (by positivity)
      rw [hsq2]
    have h2 : (1:ℝ) + R^4 * (z⁻¹)^4 = 1 + R^4 / z^4 := by
      rw [div_eq_mul_inv, inv_pow]
    rw [h2]
    exact h1.symm
  have := hsqrt1.congr' heq.symm
  simpa using this

end RadialTransform
end GKP

open Filter
open scoped Topology BigOperators

namespace GKP
namespace Asym
variable {d : ℕ}

abbrev X (d : ℕ) := Fin d → ℝ

noncomputable def pdx (f : X d → ℝ) (x : X d) (ν : Fin d) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x ν t)) (x ν)

noncomputable def delta (μ ν : Fin d) : ℝ := if μ = ν then (1:ℝ) else 0

noncomputable def jet (ξ : X d → X d) (x : X d) (ν μ : Fin d) : ℝ :=
  pdx (fun y => ξ y ν) x μ

noncomputable def divergence (ξ : X d → X d) (x : X d) : ℝ := ∑ μ, jet ξ x μ μ

noncomputable def confForm (ξ : X d → X d) (A : X d → ℝ) (x : X d) (μ ν : Fin d) : ℝ :=
  jet ξ x μ ν + jet ξ x ν μ - 2 * A x * delta μ ν

def ConformalKilling (ξ : X d → X d) (A : X d → ℝ) (x : X d) : Prop :=
  ∀ μ ν, confForm ξ A x μ ν = 0

noncomputable def zetaX (ξ B : X d → X d) (x : X d) (z : ℝ) (μ : Fin d) : ℝ :=
  ξ x μ + z^2 * B x μ

noncomputable def zetaZ (A : X d → ℝ) (x : X d) (z : ℝ) : ℝ := z * A x

noncomputable def dspat (ξ B : X d → X d) (x : X d) (z : ℝ) (ν μ : Fin d) : ℝ :=
  jet ξ x ν μ + z^2 * jet B x ν μ

noncomputable def dzetaX (ξ B : X d → X d) (x : X d) (z : ℝ) (ν : Fin d) : ℝ :=
  deriv (fun t : ℝ => zetaX ξ B x t ν) z

noncomputable def dmuZetaZ (A : X d → ℝ) (x : X d) (z : ℝ) (μ : Fin d) : ℝ :=
  pdx (fun y => zetaZ A y z) x μ

noncomputable def dzetaZ (A : X d → ℝ) (x : X d) (z : ℝ) : ℝ :=
  deriv (fun t : ℝ => zetaZ A x t) z

noncomputable def dGmumu (ξ B : X d → X d) (A : X d → ℝ) (x : X d) (z : ℝ) (μ ν : Fin d) : ℝ :=
  -2 * (1/z^3) * zetaZ A x z * delta μ ν
    + (1/z^2) * (dspat ξ B x z ν μ + dspat ξ B x z μ ν)

noncomputable def dGmuz (ξ B : X d → X d) (A : X d → ℝ) (x : X d) (z : ℝ) (μ : Fin d) : ℝ :=
  (1/z^2) * (dzetaX ξ B x z μ + dmuZetaZ A x z μ)

noncomputable def dGzz (A : X d → ℝ) (x : X d) (z : ℝ) : ℝ :=
  -2 * (1/z^3) * zetaZ A x z + 2 * (1/z^2) * dzetaZ A x z

lemma dzetaX_eq (ξ B : X d → X d) (x : X d) (z : ℝ) (ν : Fin d) :
    dzetaX ξ B x z ν = 2 * z * B x ν := by
  unfold dzetaX zetaX
  rw [deriv_const_add]
  rw [deriv_mul_const_field (u := fun t : ℝ => t^2) (v := B x ν)]
  rw [deriv_pow_field]
  ring

lemma dzetaZ_eq (A : X d → ℝ) (x : X d) (z : ℝ) : dzetaZ A x z = A x := by
  unfold dzetaZ zetaZ
  rw [deriv_mul_const_field (u := fun t : ℝ => t) (v := A x)]
  simp

lemma dmuZetaZ_eq (A : X d → ℝ) (x : X d) (z : ℝ) (μ : Fin d) :
    dmuZetaZ A x z μ = z * pdx A x μ := by
  unfold dmuZetaZ zetaZ pdx
  rw [deriv_const_mul_field (u := z)]

lemma pdx_zetaX (ξ B : X d → X d) (x : X d) (z : ℝ) (ν μ : Fin d)
    (hξ : DifferentiableAt ℝ (fun t : ℝ => ξ (Function.update x μ t) ν) (x μ))
    (hB : DifferentiableAt ℝ (fun t : ℝ => B (Function.update x μ t) ν) (x μ)) :
    pdx (fun y => zetaX ξ B y z ν) x μ = dspat ξ B x z ν μ := by
  unfold pdx zetaX dspat jet
  change deriv ((fun t : ℝ => ξ (Function.update x μ t) ν)
      + (fun t : ℝ => z^2 * B (Function.update x μ t) ν)) (x μ)
    = deriv (fun t : ℝ => ξ (Function.update x μ t) ν) (x μ)
      + z^2 * deriv (fun t : ℝ => B (Function.update x μ t) ν) (x μ)
  rw [deriv_add hξ (hB.const_mul (z^2)), deriv_const_mul (z^2) hB]

lemma dGzz_eq_zero (A : X d → ℝ) (x : X d) {z : ℝ} (hz : z ≠ 0) :
    dGzz A x z = 0 := by
  unfold dGzz
  rw [dzetaZ_eq]
  have hzz : zetaZ A x z = z * A x := rfl
  rw [hzz]
  field_simp
  ring

lemma dGmuz_eq (ξ B : X d → X d) (A : X d → ℝ) (x : X d) {z : ℝ} (hz : z ≠ 0) (μ : Fin d) :
    dGmuz ξ B A x z μ = (1/z) * (pdx A x μ + 2 * B x μ) := by
  unfold dGmuz
  rw [dzetaX_eq, dmuZetaZ_eq]
  field_simp
  ring

lemma dGmumu_eq (ξ B : X d → X d) (A : X d → ℝ) (x : X d) {z : ℝ} (hz : z ≠ 0) (μ ν : Fin d) :
    dGmumu ξ B A x z μ ν
      = (1/z^2) * confForm ξ A x μ ν + (jet B x ν μ + jet B x μ ν) := by
  have hzA : zetaZ A x z = z * A x := rfl
  unfold dGmumu confForm dspat
  rw [hzA]
  field_simp
  ring

lemma tendsto_sq_nhdsWithin : Tendsto (fun z : ℝ => z^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => z^2) (𝓝 (0:ℝ)) (𝓝 ((0:ℝ)^2)) :=
    (show Tendsto (fun z : ℝ => z) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) from tendsto_id).pow 2
  simpa using h.mono_left nhdsWithin_le_nhds

lemma eq_zero_of_tendsto_add_div_sq {C D L : ℝ}
    (h : Tendsto (fun z : ℝ => C / z^2 + D) (𝓝[>] (0:ℝ)) (𝓝 L)) : C = 0 := by
  have hw : Tendsto (fun z : ℝ => z^2 * (C / z^2 + D)) (𝓝[>] (0:ℝ)) (𝓝 (0 * L)) :=
    tendsto_sq_nhdsWithin.mul h
  have heq : (fun z : ℝ => z^2 * (C / z^2 + D)) =ᶠ[𝓝[>] (0:ℝ)] (fun z => C + D*z^2) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
    have hz0 : z ≠ 0 := ne_of_gt hz
    field_simp
  have hw2 : Tendsto (fun z : ℝ => C + D*z^2) (𝓝[>] (0:ℝ)) (𝓝 (0 * L)) := hw.congr' heq
  have h2 : Tendsto (fun z : ℝ => C + D*z^2) (𝓝[>] (0:ℝ)) (𝓝 C) := by
    have hDz : Tendsto (fun z : ℝ => D*z^2) (𝓝[>] (0:ℝ)) (𝓝 (D*0)) :=
      tendsto_const_nhds.mul tendsto_sq_nhdsWithin
    simpa using tendsto_const_nhds.add hDz
  have huniq : C = 0 * L := tendsto_nhds_unique h2 (by simpa [mul_zero] using hw2)
  simpa using huniq

lemma eq_zero_of_tendsto_div_sq {E L : ℝ}
    (h : Tendsto (fun z : ℝ => E / z^2) (𝓝[>] (0:ℝ)) (𝓝 L)) : E = 0 := by
  have hw : Tendsto (fun z : ℝ => z^2 * (E / z^2)) (𝓝[>] (0:ℝ)) (𝓝 (0 * L)) :=
    tendsto_sq_nhdsWithin.mul h
  have heq : (fun z : ℝ => z^2 * (E / z^2)) =ᶠ[𝓝[>] (0:ℝ)] (fun _ => E) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
    have hz0 : z ≠ 0 := ne_of_gt hz
    field_simp
  have hw2 : Tendsto (fun _ : ℝ => E) (𝓝[>] (0:ℝ)) (𝓝 (0 * L)) := hw.congr' heq
  have h2 : Tendsto (fun _ : ℝ => E) (𝓝[>] (0:ℝ)) (𝓝 E) := tendsto_const_nhds
  have huniq : E = 0 * L := tendsto_nhds_unique h2 (by simpa [mul_zero] using hw2)
  simpa using huniq

noncomputable def BoundaryAllowed (ξ B : X d → X d) (A : X d → ℝ) (x : X d) : Prop :=
  (∀ μ ν, ∃ L : ℝ, Tendsto (fun z : ℝ => dGmumu ξ B A x z μ ν) (𝓝[>] (0:ℝ)) (𝓝 L)) ∧
  (∀ μ, ∃ L : ℝ, Tendsto (fun z : ℝ => dGmuz ξ B A x z μ / z) (𝓝[>] (0:ℝ)) (𝓝 L)) ∧
  (∃ L : ℝ, Tendsto (fun z : ℝ => dGzz A x z) (𝓝[>] (0:ℝ)) (𝓝 L))

variable (ξ : X d → X d) (A : X d → ℝ) (B : X d → X d)

lemma tendsto_dGmumu_of_confForm_zero (x : X d) (μ ν : Fin d)
    (h : confForm ξ A x μ ν = 0) :
    Tendsto (fun z : ℝ => dGmumu ξ B A x z μ ν) (𝓝[>] (0:ℝ))
      (𝓝 (jet B x ν μ + jet B x μ ν)) := by
  have heq : (fun z : ℝ => jet B x ν μ + jet B x μ ν) =ᶠ[𝓝[>] (0:ℝ)]
      (fun z : ℝ => dGmumu ξ B A x z μ ν) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
    rw [dGmumu_eq ξ B A x (ne_of_gt hz) μ ν, h]
    ring
  exact tendsto_const_nhds.congr' heq

lemma tendsto_dGmuz_of_E_zero (x : X d) (μ : Fin d)
    (h : pdx A x μ + 2 * B x μ = 0) :
    Tendsto (fun z : ℝ => dGmuz ξ B A x z μ / z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have heq : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun z : ℝ => dGmuz ξ B A x z μ / z) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
    rw [dGmuz_eq ξ B A x (ne_of_gt hz) μ, h]
    field_simp
    ring
  exact tendsto_const_nhds.congr' heq

lemma tendsto_dGzz_zero (x : X d) :
    Tendsto (fun z : ℝ => dGzz A x z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have heq : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝[>] (0:ℝ)] (fun z : ℝ => dGzz A x z) := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
    exact (dGzz_eq_zero A x (ne_of_gt hz)).symm
  exact tendsto_const_nhds.congr' heq

theorem boundaryAllowed_iff (x : X d) :
    BoundaryAllowed ξ B A x ↔ ConformalKilling ξ A x ∧ (∀ μ, pdx A x μ + 2 * B x μ = 0) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    constructor
    · intro μ ν
      obtain ⟨L, hL⟩ := h1 μ ν
      have hL1 : Tendsto (fun z : ℝ => (1/z^2) * confForm ξ A x μ ν
            + (jet B x ν μ + jet B x μ ν)) (𝓝[>] (0:ℝ)) (𝓝 L) := by
        refine hL.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
        exact dGmumu_eq ξ B A x (ne_of_gt hz) μ ν
      have hL2 : Tendsto (fun z : ℝ => confForm ξ A x μ ν / z^2
            + (jet B x ν μ + jet B x μ ν)) (𝓝[>] (0:ℝ)) (𝓝 L) := by
        refine hL1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
        field_simp
      exact eq_zero_of_tendsto_add_div_sq hL2
    · intro μ
      obtain ⟨L, hL⟩ := h2 μ
      have hL1 : Tendsto (fun z : ℝ => (pdx A x μ + 2 * B x μ) / z^2)
          (𝓝[>] (0:ℝ)) (𝓝 L) := by
        refine hL.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : (0:ℝ) < z)
        rw [dGmuz_eq ξ B A x (ne_of_gt hz) μ]
        field_simp
      exact eq_zero_of_tendsto_div_sq hL1
  · rintro ⟨hCK, hE⟩
    refine ⟨?_, ?_, ?_⟩
    · intro μ ν
      exact ⟨_, tendsto_dGmumu_of_confForm_zero ξ A B x μ ν (hCK μ ν)⟩
    · intro μ
      exact ⟨0, tendsto_dGmuz_of_E_zero ξ A B x μ (hE μ)⟩
    · exact ⟨0, tendsto_dGzz_zero A x⟩

noncomputable def A_of_div (ξ : X d → X d) (x : X d) : ℝ := divergence ξ x / (d : ℝ)

noncomputable def B_corrected (ξ : X d → X d) (x : X d) (μ : Fin d) : ℝ :=
  -(1/2) * pdx (A_of_div ξ) x μ

noncomputable def B_paper (ξ : X d → X d) (x : X d) (μ : Fin d) : ℝ :=
  - pdx (A_of_div ξ) x μ

theorem boundaryAllowed_corrected (x : X d) :
    BoundaryAllowed ξ (B_corrected ξ) (A_of_div ξ) x ↔ ConformalKilling ξ (A_of_div ξ) x := by
  rw [boundaryAllowed_iff]
  constructor
  · intro h; exact h.1
  · intro h
    refine ⟨h, ?_⟩
    intro μ
    unfold B_corrected
    ring

theorem boundaryAllowed_paper (x : X d) :
    BoundaryAllowed ξ (B_paper ξ) (A_of_div ξ) x ↔
      ConformalKilling ξ (A_of_div ξ) x ∧ (∀ μ, pdx (A_of_div ξ) x μ = 0) := by
  rw [boundaryAllowed_iff]
  constructor
  · rintro ⟨hCK, hE⟩
    refine ⟨hCK, ?_⟩
    intro μ
    have h := hE μ
    unfold B_paper at h
    linarith
  · rintro ⟨hCK, hA⟩
    refine ⟨hCK, ?_⟩
    intro μ
    unfold B_paper
    rw [hA μ]
    ring

theorem trace_of_conformalKilling (x : X d) (h : ConformalKilling ξ A x) (hd : (d:ℝ) ≠ 0) :
    A x = divergence ξ x / (d:ℝ) := by
  have hconf : ∀ ν : Fin d, confForm ξ A x ν ν = jet ξ x ν ν + jet ξ x ν ν - 2 * A x := by
    intro ν
    unfold confForm delta
    simp
  have hsum : ∑ ν : Fin d, (jet ξ x ν ν + jet ξ x ν ν - 2 * A x) = 0 := by
    have h1 : (∑ ν : Fin d, (jet ξ x ν ν + jet ξ x ν ν - 2 * A x))
        = ∑ ν : Fin d, confForm ξ A x ν ν :=
      Finset.sum_congr rfl (fun ν _ => (hconf ν).symm)
    rw [h1]
    exact Finset.sum_eq_zero (fun ν _ => h ν ν)
  have h1 : (∑ ν : Fin d, jet ξ x ν ν) = divergence ξ x := rfl
  have hsplit : (∑ ν : Fin d, (jet ξ x ν ν + jet ξ x ν ν - 2 * A x))
      = 2 * divergence ξ x - 2 * A x * d := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1]
    simp [Finset.sum_const, Finset.card_univ]
    ring
  have h0 : 2 * divergence ξ x - 2 * A x * d = 0 := by
    rw [← hsplit]
    exact hsum
  have hmul : A x * (d:ℝ) = divergence ξ x := by linarith
  rw [eq_div_iff hd]
  linarith

end Asym
end GKP

open Filter
open scoped Topology Matrix

namespace GKP
namespace Framework

abbrev Target := Fin 4 → ℝ

abbrev Worldsheet := Fin 2 → ℝ

noncomputable def wsMetric (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp φ • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem wsMetric_det (φ : ℝ) : (wsMetric φ).det = Real.exp (2*φ) := by
  unfold wsMetric
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
  norm_num
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

noncomputable def wsLagrangian (a Φ : ℝ → ℝ) (φ R2 : ℝ)
    (dphi : Fin 2 → ℝ) (dX : Fin 2 → Target) : ℝ :=
  (1/2) * (∑ i : Fin 2, (dphi i)^2)
    + a φ * (∑ i : Fin 2, ∑ m : Fin 4, (dX i m)^2)
    + Φ φ * R2

noncomputable def momentumPhase (p X : Target) : ℝ :=
  Real.exp (∑ m : Fin 4, p m * X m)

noncomputable def vertexOperator (Ψ : ℝ → ℝ) (p : Target) (φ : ℝ) (X : Target) : ℝ :=
  Ψ φ * momentumPhase p X

def IsConstrainedMinimum {α : Type*} (S : α → ℝ) (bc : α → Prop) (φ : α) : Prop :=
  bc φ ∧ ∀ ψ, bc ψ → S φ ≤ S ψ

def GKPW {α : Type*} (W : α → ℝ) (S : α → ℝ) (bc : α → Prop) : Prop :=
  ∃ φ, IsConstrainedMinimum S bc φ ∧ W = fun _ => S φ

theorem gkpw_eq_min {α : Type*} (W : α → ℝ) (S : α → ℝ) (bc : α → Prop)
    (h : GKPW W S bc) : ∃ φ, IsConstrainedMinimum S bc φ ∧ ∀ ψ, W ψ = S φ := by
  obtain ⟨φ, hφ, hW⟩ := h
  exact ⟨φ, hφ, fun ψ => by rw [congrFun hW ψ]⟩

noncomputable def dilatonSource (gYM F2 : ℝ) : ℝ := (1/(4*gYM^2)) * F2

def gravitonSource (T : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := T

noncomputable def sourceCoupling (φ O : ℝ) : ℝ := φ * O

noncomputable def AdSBoundaryCondition (g : ℝ → Fin 4 → Fin 4 → ℝ) (R : ℝ) : Prop :=
  ∃ g0 : Fin 4 → Fin 4 → ℝ,
    ∀ μ ν : Fin 4, Tendsto (fun z : ℝ => (z^2 / R^2) * g z μ ν) (𝓝[>] R) (𝓝 (g0 μ ν))

noncomputable def linearCoupling (h T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1/2) * ∑ μ : Fin 4, ∑ ν : Fin 4, h μ ν * T μ ν

theorem z_mul_a (R φ : ℝ) : Basic.zOfPhi R φ * Geometry.aOfPhi R φ = R := by
  unfold Basic.zOfPhi Geometry.aOfPhi
  rw [mul_assoc, ← Real.exp_add]
  have h : -φ / R + φ / R = 0 := by ring
  rw [h, Real.exp_zero]
  ring

noncomputable def partialWaveOperator (ℓ : ℕ) (X : Fin ℓ → ℝ) (F2 : ℝ) : ℝ :=
  (∏ i, X i) * F2

noncomputable def partialWaveDimension (ℓ : ℕ) : ℝ := 4 + (ℓ : ℝ)

theorem partialWaveDimension_eq (ℓ : ℕ) :
    partialWaveDimension ℓ = 2 + ((ℓ : ℝ) + 2) := by
  unfold partialWaveDimension
  ring

theorem partialWaveDimension_zero : partialWaveDimension 0 = 4 := by
  unfold partialWaveDimension
  norm_num

end Framework
end GKP

open scoped Topology

namespace GKP
namespace Spectrum

lemma indicial_massless (α : ℝ) : α^2 - 4*α = α*(α-4) := by ring

lemma indicial_partial (ℓ α : ℝ) :
    α^2 - 4*α - ℓ*(ℓ+4) = (α - (ℓ+4))*(α + ℓ) := by ring

lemma indicial_massive (α μ : ℝ) : α^2 - 4*α - μ = (α-2)^2 - (4+μ) := by ring

theorem delta_sWave : (4:ℝ)^2 - 4*4 - 0 = 0 := by norm_num

theorem delta_partial (ℓ : ℝ) : (4+ℓ)^2 - 4*(4+ℓ) - ℓ*(ℓ+4) = 0 := by ring

noncomputable def nu (mR : ℝ) : ℝ := Real.sqrt (4 + mR^2)

theorem delta_massive (mR : ℝ) : (2 + nu mR)^2 - 4*(2+nu mR) - mR^2 = 0 := by
  have h : (nu mR)^2 = 4 + mR^2 := Real.sq_sqrt (by positivity)
  unfold nu at h ⊢
  nlinarith

theorem nu_partial (ℓ : ℝ) (hℓ : 0 ≤ ℓ) : Real.sqrt (4 + ℓ*(ℓ+4)) = ℓ + 2 := by
  rw [show 4 + ℓ*(ℓ+4) = (ℓ+2)^2 by ring, Real.sqrt_sq (by linarith)]

theorem delta_partial_eq (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    2 + Real.sqrt (4 + ℓ*(ℓ+4)) = 4 + ℓ := by
  rw [nu_partial ℓ hℓ]
  ring

theorem mR_sq {g N α' n m R : ℝ} (hg : 0 < g) (hN : 0 < N) (hα : 0 < α') (hR : 0 < R)
    (hR4 : R^4 = 2*N*g^2*(α')^2) (hm : m^2 = 4*n/α') :
    (m*R)^2 = 4*n*g*Real.sqrt (2*N) := by
  have hR2 : R^2 = g*α'*Real.sqrt (2*N) := by
    have h1 : R^2 = Real.sqrt (R^4) := by
      rw [show R^4 = (R^2)^2 by ring]
      exact (Real.sqrt_sq (by positivity)).symm
    rw [h1, hR4]
    rw [show 2*N*g^2*(α')^2 = (g*α')^2 * (2*N) by ring]
    rw [Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_sq (by positivity)]
  have h2 : (m*R)^2 = m^2 * R^2 := by ring
  rw [h2, hm, hR2]
  field_simp

theorem delta_formula (x : ℝ) :
    2 + Real.sqrt (4 + 4*x) = 2 + 2*Real.sqrt (1 + x) := by
  have h4 : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show 4 + 4*x = 4*(1+x) by ring]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), h4]

theorem two_sqrt_le_delta (x : ℝ) (_hx : 0 ≤ x) :
    2*Real.sqrt x ≤ 2 + Real.sqrt (4 + 4*x) := by
  have h4 : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : Real.sqrt (4*x) ≤ Real.sqrt (4 + 4*x) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (4*x) = 2*Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), h4]
  rw [← h2]
  linarith

theorem delta_le_two_sqrt_add (x : ℝ) (hx : 0 ≤ x) :
    2 + Real.sqrt (4 + 4*x) ≤ 2*Real.sqrt x + 4 := by
  have hb : 0 ≤ 2*Real.sqrt x + 2 := by positivity
  have hle : Real.sqrt (4 + 4*x) ≤ 2*Real.sqrt x + 2 := by
    rw [Real.sqrt_le_left hb]
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  linarith

theorem delta_grows (M : ℝ) : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → M ≤ 2 + Real.sqrt (4 + 4*x) := by
  by_cases hM : M ≤ 0
  · exact ⟨0, fun x _ => by linarith [Real.sqrt_nonneg (4 + 4*x)]⟩
  · refine ⟨max 0 ((M/2)^2), fun x hx => ?_⟩
    have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : (M/2)^2 ≤ x := le_trans (le_max_right _ _) hx
    have hsq : M/2 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by linarith) hx0]
      exact hx2
    have hb := two_sqrt_le_delta x hx0
    linarith

end Spectrum
end GKP

open Filter
open scoped Topology BigOperators

namespace GKP
namespace BesselExpansion

noncomputable def HGF (b : ℂ) (x : ℂ) : ℂ := Complex.regularizedHGFun 0 {b} x

theorem HGF_zero (b : ℂ) : HGF b 0 = 1 / Complex.Gamma b := by
  unfold HGF
  rw [Complex.regularizedHGFun_zero]
  unfold Complex.regularizedHGFunCoeff
  simp

theorem HGF_continuousAt (b : ℂ) : ContinuousAt (HGF b) 0 :=
  (Complex.analyticAt_regularizedHGFun_zero (b := {b}) 0).continuousAt

theorem HGF_slope (b : ℂ) :
    Tendsto (fun x : ℂ => (HGF b x - HGF b 0) / x) (𝓝[≠] (0:ℂ))
      (𝓝 (deriv (HGF b) 0)) := by
  have h : HasDerivAt (HGF b) (deriv (HGF b) 0) 0 :=
    ((Complex.analyticAt_regularizedHGFun_zero (b := {b}) 0).differentiableAt).hasDerivAt
  have hfun : (fun x : ℂ => (HGF b x - HGF b 0) / x) = slope (HGF b) 0 := by
    funext x
    simp [slope, sub_zero, div_eq_mul_inv, smul_eq_mul, mul_comm]
  rw [hfun]
  exact h.tendsto_slope

noncomputable def IνR (ν u : ℝ) : ℝ :=
  Real.rpow (u/2) ν * (HGF ((ν:ℂ) + 1) (((u^2/4 : ℝ) : ℂ))).re

theorem arg_tendsto_zero :
    Tendsto (fun u : ℝ => ((u^2/4 : ℝ) : ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u^2/4) (𝓝 (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => u^2/4) := by fun_prop
    simpa using hc.tendsto 0
  have h2 : Tendsto (fun u : ℝ => u^2/4) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    h.mono_left nhdsWithin_le_nhds
  exact (Complex.continuous_ofReal.tendsto 0).comp h2

theorem IνR_normalized (ν : ℝ) :
    Tendsto (fun u : ℝ => IνR ν u / Real.rpow (u/2) ν) (𝓝[>] (0:ℝ))
      (𝓝 (1 / Real.Gamma (ν+1))) := by
  have hHGF : Tendsto (fun u : ℝ => HGF ((ν:ℂ) + 1) (((u^2/4 : ℝ) : ℂ)))
      (𝓝[>] (0:ℝ)) (𝓝 (HGF ((ν:ℂ) + 1) 0)) :=
    (HGF_continuousAt ((ν:ℂ)+1)).tendsto.comp arg_tendsto_zero
  have hre : Tendsto (fun u : ℝ => (HGF ((ν:ℂ) + 1) (((u^2/4 : ℝ) : ℂ))).re)
      (𝓝[>] (0:ℝ)) (𝓝 ((HGF ((ν:ℂ) + 1) 0).re)) :=
    (Complex.continuous_re.tendsto _).comp hHGF
  have hval : ((HGF ((ν:ℂ) + 1) 0).re) = 1 / Real.Gamma (ν+1) := by
    rw [HGF_zero]
    rw [show ((ν:ℂ) + 1) = ((ν+1 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.Gamma_ofReal]
    simp
  rw [← hval]
  refine hre.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : (0:ℝ) < u)
  unfold IνR
  have hpos : 0 < u/2 := by linarith
  have hrp : Real.rpow (u/2) ν ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos ν)
  field_simp

noncomputable def KνR (ν u : ℝ) : ℝ :=
  (Real.pi/2) / Real.sin (Real.pi*ν) * (IνR (-ν) u - IνR ν u)

noncomputable def I1 (ν u : ℝ) : ℝ := IνR (-ν) u / Real.rpow (u/2) (-ν)

noncomputable def I2 (ν u : ℝ) : ℝ := IνR ν u / Real.rpow (u/2) ν

theorem I1_tendsto (ν : ℝ) :
    Tendsto (fun u : ℝ => I1 ν u) (𝓝[>] (0:ℝ)) (𝓝 (1 / Real.Gamma (1-ν))) := by
  simpa [I1, sub_eq_add_neg, add_comm] using IνR_normalized (-ν)

theorem I2_tendsto (ν : ℝ) :
    Tendsto (fun u : ℝ => I2 ν u) (𝓝[>] (0:ℝ)) (𝓝 (1 / Real.Gamma (ν+1))) :=
  IνR_normalized ν

lemma rpow_weight_one {ν : ℝ} {u : ℝ} (hu : 0 < u) :
    Real.rpow u ν * Real.rpow (u/2) (-ν) = (2:ℝ)^ν := by
  have hu2 : 0 < u/2 := by linarith
  have h : Real.rpow u ν = (2:ℝ)^ν * Real.rpow (u/2) ν := by
    have h1 : Real.rpow (2*(u/2)) ν = (2:ℝ)^ν * Real.rpow (u/2) ν :=
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (le_of_lt hu2)
    conv_lhs => rw [show u = 2*(u/2) by ring]
    exact h1
  rw [h]
  have hp : Real.rpow (u/2) ν * Real.rpow (u/2) (-ν) = 1 := by
    rw [show Real.rpow (u/2) ν * Real.rpow (u/2) (-ν)
        = Real.rpow (u/2) (ν + (-ν)) from (Real.rpow_add hu2 ν (-ν)).symm]
    ring_nf
    exact Real.rpow_zero _
  rw [show (2:ℝ)^ν * Real.rpow (u/2) ν * Real.rpow (u/2) (-ν)
      = (2:ℝ)^ν * (Real.rpow (u/2) ν * Real.rpow (u/2) (-ν)) by ring, hp]
  ring

lemma rpow_weight_two {ν : ℝ} {u : ℝ} (hu : 0 < u) :
    Real.rpow u ν * Real.rpow (u/2) ν = (2:ℝ)^ν * Real.rpow (u/2) (2*ν) := by
  have hu2 : 0 < u/2 := by linarith
  have h : Real.rpow u ν = (2:ℝ)^ν * Real.rpow (u/2) ν := by
    have h1 : Real.rpow (2*(u/2)) ν = (2:ℝ)^ν * Real.rpow (u/2) ν :=
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (le_of_lt hu2)
    conv_lhs => rw [show u = 2*(u/2) by ring]
    exact h1
  rw [h]
  have hp : Real.rpow (u/2) ν * Real.rpow (u/2) ν = Real.rpow (u/2) (2*ν) := by
    rw [show Real.rpow (u/2) ν * Real.rpow (u/2) ν = Real.rpow (u/2) (ν + ν)
        from (Real.rpow_add hu2 ν ν).symm]
    congr 1
    ring
  rw [show (2:ℝ)^ν * Real.rpow (u/2) ν * Real.rpow (u/2) ν
      = (2:ℝ)^ν * (Real.rpow (u/2) ν * Real.rpow (u/2) ν) by ring, hp]

theorem coeff_eq {ν : ℝ} (hsin : Real.sin (Real.pi*ν) ≠ 0) (hΓ : Real.Gamma ν ≠ 0) :
    (2 * ((Real.pi/2) / Real.sin (Real.pi*ν)) / Real.Gamma ν) = Real.Gamma (1-ν) := by
  have hrefl := Real.Gamma_mul_Gamma_one_sub ν
  rw [div_eq_iff hΓ]
  calc 2 * ((Real.pi/2) / Real.sin (Real.pi*ν))
      = Real.pi / Real.sin (Real.pi*ν) := by field_simp
    _ = Real.Gamma ν * Real.Gamma (1-ν) := hrefl.symm
    _ = Real.Gamma (1-ν) * Real.Gamma ν := mul_comm _ _

lemma rpow_tendsto_zero {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ => Real.rpow x y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.rpow x (-y)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith : -y < 0)
  have hinv := h.inv_tendsto_atTop
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change (Real.rpow x (-y))⁻¹ = Real.rpow x y
  rw [show Real.rpow x (-y) = (Real.rpow x y)⁻¹ from Real.rpow_neg (le_of_lt hx) y]
  simp

theorem KνR_leading {ν : ℝ} (hν : 0 < ν)
    (hsin : Real.sin (Real.pi*ν) ≠ 0) (hΓ : Real.Gamma ν ≠ 0)
    (hΓ1 : Real.Gamma (1-ν) ≠ 0) :
    Tendsto (fun u : ℝ => KνR ν u / ((2:ℝ)^(ν-1) * Real.Gamma ν * Real.rpow u (-ν)))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  set c := (Real.pi/2) / Real.sin (Real.pi*ν) with hc
  have hI1 := I1_tendsto ν
  have hI2 := I2_tendsto ν
  have hw : Tendsto (fun u : ℝ => Real.rpow (u/2) (2*ν)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ => (u/2)^2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      have h1 : Tendsto (fun u : ℝ => (u/2)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun u : ℝ => (u/2)^2) := by fun_prop
        have ht : Tendsto (fun u : ℝ => (u/2)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
          have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
          simpa using this
        exact ht
      have h2pos : ∀ᶠ u in 𝓝[>] (0:ℝ), (0:ℝ) < (u/2)^2 := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : (0:ℝ) < u := by simpa using hu
        exact sq_pos_of_pos (by linarith : (0:ℝ) < u/2)
      exact tendsto_nhdsWithin_iff.mpr ⟨h1, h2pos⟩
    have hcomp := (rpow_tendsto_zero hν).comp h2
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (0:ℝ) < u := by simpa using hu
    have hu2 : 0 < u/2 := by linarith
    have heq : Real.rpow (u/2) (2*ν) = Real.rpow ((u/2)^2) ν := by
      rw [show Real.rpow (u/2) (2*ν) = Real.rpow (Real.rpow (u/2) 2) ν
          from Real.rpow_mul (le_of_lt hu2) 2 ν]
      have h2eq : Real.rpow (u/2) 2 = (u/2)^2 := by
        simpa using Real.rpow_natCast (u/2) 2
      rw [h2eq]
    exact heq.symm
  have hprod : Tendsto (fun u : ℝ => Real.rpow (u/2) (2*ν) * I2 ν u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hw.mul hI2
  have hlim : Tendsto (fun u : ℝ => I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u)
      (𝓝[>] (0:ℝ)) (𝓝 (1 / Real.Gamma (1-ν))) := by
    have h := hI1.sub hprod
    simpa using h
  have hfinal : Tendsto
      (fun u : ℝ => (2*c/Real.Gamma ν) * (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h := hlim.const_mul (2*c/Real.Gamma ν)
    have hval : (2*c/Real.Gamma ν) * (Real.Gamma (1-ν))⁻¹ = 1 := by
      rw [coeff_eq hsin hΓ]
      exact mul_inv_cancel₀ hΓ1
    simpa [hval] using h
  have heq : (fun u : ℝ => KνR ν u / ((2:ℝ)^(ν-1) * Real.Gamma ν * Real.rpow u (-ν)))
      =ᶠ[𝓝[>] (0:ℝ)] (fun u : ℝ => (2*c/Real.Gamma ν) * (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (0:ℝ) < u := by simpa using hu
    have hu2 : 0 < u/2 := by linarith
    have hrp : Real.rpow u (-ν) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu' (-ν))
    have h2p : (2:ℝ)^(ν-1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) (ν-1))
    have hneg : Real.rpow u (-ν) = (Real.rpow u ν)⁻¹ := by
      rw [show Real.rpow u (-ν) = (Real.rpow u ν)⁻¹ from Real.rpow_neg (le_of_lt hu') ν]
    have hsv : (2:ℝ)^ν = 2 * (2:ℝ)^(ν-1) := by
      have h := Real.rpow_add (x := 2) (by norm_num : (0:ℝ) < 2) 1 (ν-1)
      rw [show (1:ℝ) + (ν-1) = ν by ring] at h
      rw [h, Real.rpow_one]
    have hnp1 : Real.rpow (u/2) (-ν) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu2 (-ν))
    have hnp2 : Real.rpow (u/2) ν ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu2 ν)
    have hI1e : IνR (-ν) u = Real.rpow (u/2) (-ν) * I1 ν u := by
      unfold I1; field_simp
    have hI2e : IνR ν u = Real.rpow (u/2) ν * I2 ν u := by
      unfold I2; field_simp
    have e1 : IνR (-ν) u / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))
        = (2/Real.Gamma ν) * I1 ν u := by
      rw [hI1e, hneg]
      field_simp
      rw [show Real.rpow (u/2) (-ν) * I1 ν u * u.rpow ν
          = I1 ν u * (u.rpow ν * Real.rpow (u/2) (-ν)) by ring]
      rw [show Real.rpow u ν * Real.rpow (u/2) (-ν) = (2:ℝ)^ν from rpow_weight_one hu']
      rw [hsv]
      ring
    have e2 : IνR ν u / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))
        = (2/Real.Gamma ν) * (Real.rpow (u/2) (2*ν) * I2 ν u) := by
      have hnp : Real.rpow (u/2) ν ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu2 ν)
      rw [hI2e]
      rw [hneg]
      field_simp
      rw [show Real.rpow (u/2) ν * I2 ν u * u.rpow ν
          = I2 ν u * (u.rpow ν * Real.rpow (u/2) ν) by ring]
      rw [show Real.rpow u ν * Real.rpow (u/2) ν = (2:ℝ)^ν * Real.rpow (u/2) (2*ν) from rpow_weight_two hu']
      rw [hsv]
      ring
    unfold KνR
    rw [show c * (IνR (-ν) u - IνR ν u) / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))
        = c * (IνR (-ν) u / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν)))
          - c * (IνR ν u / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))) by ring]
    rw [e1, e2]
    ring

  exact hfinal.congr' heq.symm

theorem HGF_slope_bounded (b : ℂ) :
    ∃ C : ℝ, ∀ᶠ x : ℂ in 𝓝[≠] (0:ℂ), ‖(HGF b x - HGF b 0) / x‖ ≤ C := by
  have h := HGF_slope b
  refine ⟨‖deriv (HGF b) 0‖ + 1, ?_⟩
  have hb : ∀ᶠ x : ℂ in 𝓝[≠] (0:ℂ),
      (HGF b x - HGF b 0) / x ∈ Metric.closedBall (deriv (HGF b) 0) 1 :=
    h.eventually (Metric.closedBall_mem_nhds _ (by norm_num))
  filter_upwards [hb] with x hx
  have hd : dist ((HGF b x - HGF b 0) / x) (deriv (HGF b) 0) ≤ 1 :=
    Metric.mem_closedBall.mp hx
  rw [dist_eq_norm] at hd
  calc ‖(HGF b x - HGF b 0) / x‖
      = ‖((HGF b x - HGF b 0) / x - deriv (HGF b) 0) + deriv (HGF b) 0‖ := by ring_nf
    _ ≤ ‖(HGF b x - HGF b 0) / x - deriv (HGF b) 0‖ + ‖deriv (HGF b) 0‖ := norm_add_le _ _
    _ ≤ 1 + ‖deriv (HGF b) 0‖ := by linarith
    _ = ‖deriv (HGF b) 0‖ + 1 := by ring

lemma arg_ne_zero {u : ℝ} (hu : 0 < u) : ((u^2/4 : ℝ) : ℂ) ≠ 0 := by
  have h : (0:ℝ) < u^2/4 := by positivity
  exact_mod_cast h.ne'

lemma arg_tendsto_nhdsNE :
    Tendsto (fun u : ℝ => ((u^2/4 : ℝ) : ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨arg_tendsto_zero, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : (0:ℝ) < u := by simpa using hu
  exact arg_ne_zero hu'

lemma I2_eq_re_HGF {μ : ℝ} {u : ℝ} (hu : 0 < u) :
    I2 μ u = (HGF ((μ:ℂ)+1) (((u^2/4 : ℝ) : ℂ))).re := by
  unfold I2 IνR
  have hpos : 0 < u/2 := by linarith
  have hrp : Real.rpow (u/2) μ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos μ)
  field_simp

theorem I2_expansion (μ : ℝ) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      |I2 μ u - 1 / Real.Gamma (μ+1)| ≤ C * u^2 := by
  obtain ⟨C0, hC0⟩ := HGF_slope_bounded ((μ:ℂ) + 1)
  refine ⟨C0/4, ?_⟩
  have hbound : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      ‖(HGF ((μ:ℂ)+1) (((u^2/4 : ℝ) : ℂ)) - HGF ((μ:ℂ)+1) 0)
        / (((u^2/4 : ℝ) : ℂ))‖ ≤ C0 :=
    arg_tendsto_nhdsNE.eventually hC0
  have hval0 : (HGF ((μ:ℂ)+1) 0).re = 1 / Real.Gamma (μ+1) := by
    rw [HGF_zero]
    rw [show ((μ:ℂ) + 1) = ((μ+1 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.Gamma_ofReal]
    simp
  filter_upwards [hbound, self_mem_nhdsWithin] with u hb hu
  have hu' : (0:ℝ) < u := by simpa using hu
  have hxne : ((u^2/4 : ℝ) : ℂ) ≠ 0 := arg_ne_zero hu'
  have hxne' : ((u^2 / (2^2 * 4) : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0:ℝ) < u^2 / (2^2 * 4) := by positivity
    exact_mod_cast hpos.ne'
  rw [I2_eq_re_HGF hu', ← hval0]
  have hdiff : ((HGF ((μ:ℂ)+1) (((u^2/4 : ℝ) : ℂ))).re - (HGF ((μ:ℂ)+1) 0).re)
      = ((HGF ((μ:ℂ)+1) (((u^2/4 : ℝ) : ℂ)) - HGF ((μ:ℂ)+1) 0).re) := by simp
  rw [hdiff]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  rw [show HGF ((μ:ℂ)+1) (((u^2/4 : ℝ) : ℂ)) - HGF ((μ:ℂ)+1) 0
      = (((u^2/4 : ℝ) : ℂ)) * ((HGF ((μ:ℂ)+1) (((u^2/4 : ℝ) : ℂ)) - HGF ((μ:ℂ)+1) 0)
          / (((u^2/4 : ℝ) : ℂ))) by field_simp [hxne, hxne']]
  rw [norm_mul]
  have hxnorm : ‖(((u^2/4 : ℝ) : ℂ))‖ = u^2/4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hxnorm]
  calc u^2/4 * ‖(HGF ((μ:ℂ)+1) (((u^2/4 : ℝ) : ℂ)) - HGF ((μ:ℂ)+1) 0)
        / (((u^2/4 : ℝ) : ℂ))‖
      ≤ u^2/4 * C0 := by
        exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C0/4 * u^2 := by ring

theorem I1_expansion (ν : ℝ) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      |I1 ν u - 1 / Real.Gamma (1-ν)| ≤ C * u^2 := by
  obtain ⟨C, hC⟩ := I2_expansion (-ν)
  refine ⟨C, ?_⟩
  have hΓ : (-ν + 1 : ℝ) = 1 - ν := by ring
  filter_upwards [hC] with u hu
  rw [show I1 ν u = I2 (-ν) u from rfl]
  rw [show (-ν + 1 : ℝ) = 1 - ν from hΓ] at hu
  exact hu

theorem KνR_div_base_eq {ν : ℝ} (hsin : Real.sin (Real.pi*ν) ≠ 0)
    (hΓ : Real.Gamma ν ≠ 0) :
    (fun u : ℝ => KνR ν u / ((2:ℝ)^(ν-1) * Real.Gamma ν * Real.rpow u (-ν)))
      =ᶠ[𝓝[>] (0:ℝ)]
      (fun u : ℝ => (2 * ((Real.pi/2) / Real.sin (Real.pi*ν)) / Real.Gamma ν)
        * (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u)) := by
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : (0:ℝ) < u := by simpa using hu
  have hu2 : 0 < u/2 := by linarith
  have hneg : Real.rpow u (-ν) = (Real.rpow u ν)⁻¹ := by
    rw [show Real.rpow u (-ν) = (Real.rpow u ν)⁻¹ from Real.rpow_neg (le_of_lt hu') ν]
  have hsv : (2:ℝ)^ν = 2 * (2:ℝ)^(ν-1) := by
    have h := Real.rpow_add (x := 2) (by norm_num : (0:ℝ) < 2) 1 (ν-1)
    rw [show (1:ℝ) + (ν-1) = ν by ring] at h
    rw [h, Real.rpow_one]
  have hnp1 : Real.rpow (u/2) (-ν) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu2 (-ν))
  have hnp2 : Real.rpow (u/2) ν ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu2 ν)
  have hI1e : IνR (-ν) u = Real.rpow (u/2) (-ν) * I1 ν u := by
    unfold I1; field_simp
  have hI2e : IνR ν u = Real.rpow (u/2) ν * I2 ν u := by
    unfold I2; field_simp
  have e1 : IνR (-ν) u / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))
      = (2/Real.Gamma ν) * I1 ν u := by
    rw [hI1e, hneg]
    field_simp
    rw [show Real.rpow (u/2) (-ν) * I1 ν u * u.rpow ν
        = I1 ν u * (u.rpow ν * Real.rpow (u/2) (-ν)) by ring]
    rw [show Real.rpow u ν * Real.rpow (u/2) (-ν) = (2:ℝ)^ν from rpow_weight_one hu']
    rw [hsv]
    ring
  have e2 : IνR ν u / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))
      = (2/Real.Gamma ν) * (Real.rpow (u/2) (2*ν) * I2 ν u) := by
    rw [hI2e, hneg]
    field_simp
    rw [show Real.rpow (u/2) ν * I2 ν u * u.rpow ν
        = I2 ν u * (u.rpow ν * Real.rpow (u/2) ν) by ring]
    rw [show Real.rpow u ν * Real.rpow (u/2) ν = (2:ℝ)^ν * Real.rpow (u/2) (2*ν) from rpow_weight_two hu']
    rw [hsv]
    ring
  unfold KνR
  rw [show ((Real.pi/2) / Real.sin (Real.pi*ν)) * (IνR (-ν) u - IνR ν u)
        / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))
      = ((Real.pi/2) / Real.sin (Real.pi*ν)) * (IνR (-ν) u / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν)))
        - ((Real.pi/2) / Real.sin (Real.pi*ν)) * (IνR ν u / (2^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))) by ring]
  rw [e1, e2]
  ring

theorem KνR_second_order {ν : ℝ} (hν : 0 < ν)
    (hsin : Real.sin (Real.pi*ν) ≠ 0) (hΓ : Real.Gamma ν ≠ 0)
    (hΓ1 : Real.Gamma (1-ν) ≠ 0) (hΓp : Real.Gamma (ν+1) ≠ 0) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      |KνR ν u / ((2:ℝ)^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))
        - 1 + Real.rpow (u/2) (2*ν) * (Real.Gamma (1-ν)/Real.Gamma (ν+1))| ≤ C * u^2 := by
  obtain ⟨C1, hC1⟩ := I1_expansion ν
  obtain ⟨C2, hC2⟩ := I2_expansion ν
  
  have hw : Tendsto (fun u : ℝ => Real.rpow (u/2) (2*ν)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h2 : Tendsto (fun u : ℝ => (u/2)^2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      have h1 : Tendsto (fun u : ℝ => (u/2)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have hcont : Continuous (fun u : ℝ => (u/2)^2) := by fun_prop
        have ht : Tendsto (fun u : ℝ => (u/2)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
          have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
          simpa using this
        exact ht
      have h2pos : ∀ᶠ u in 𝓝[>] (0:ℝ), (0:ℝ) < (u/2)^2 := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : (0:ℝ) < u := by simpa using hu
        exact sq_pos_of_pos (by linarith : (0:ℝ) < u/2)
      exact tendsto_nhdsWithin_iff.mpr ⟨h1, h2pos⟩
    have hcomp := (rpow_tendsto_zero hν).comp h2
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (0:ℝ) < u := by simpa using hu
    have hu2 : 0 < u/2 := by linarith
    have heq : Real.rpow (u/2) (2*ν) = Real.rpow ((u/2)^2) ν := by
      rw [show Real.rpow (u/2) (2*ν) = Real.rpow (Real.rpow (u/2) 2) ν
          from Real.rpow_mul (le_of_lt hu2) 2 ν]
      have h2eq : Real.rpow (u/2) 2 = (u/2)^2 := by
        simpa using Real.rpow_natCast (u/2) 2
      rw [h2eq]
    exact heq.symm
  have hwle : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), Real.rpow (u/2) (2*ν) ≤ 1 := by
    have hb : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
        Real.rpow (u/2) (2*ν) ∈ Metric.closedBall (0:ℝ) 1 :=
      hw.eventually (Metric.closedBall_mem_nhds _ (by norm_num))
    filter_upwards [hb, self_mem_nhdsWithin] with u hu hu0
    have hu' : (0:ℝ) < u := by simpa using hu0
    have hnonneg : 0 ≤ Real.rpow (u/2) (2*ν) :=
      le_of_lt (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < u/2) (2*ν))
    have hd : |Real.rpow (u/2) (2*ν) - 0| ≤ 1 := by
      have := Metric.mem_closedBall.mp hu
      rwa [Real.dist_eq] at this
    rw [sub_zero, abs_of_nonneg hnonneg] at hd
    exact hd
  have hwneg : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 0 ≤ Real.rpow (u/2) (2*ν) := by
    filter_upwards [self_mem_nhdsWithin] with u hu0
    have hu' : (0:ℝ) < u := by simpa using hu0
    exact le_of_lt (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < u/2) (2*ν))
  have hdiv := KνR_div_base_eq (ν := ν) hsin hΓ
  refine ⟨|2 * ((Real.pi/2) / Real.sin (Real.pi*ν)) / Real.Gamma ν| * (|C1| + |C2|), ?_⟩
  filter_upwards [hC1, hC2, hwle, hwneg, hdiv] with u h1 h2 hwle' hwneg' hdiv'
  set lam := 2 * ((Real.pi/2) / Real.sin (Real.pi*ν)) / Real.Gamma ν with hlam
  have hlamEq : lam = Real.Gamma (1-ν) := by
    rw [hlam]; exact coeff_eq hsin hΓ
  have h1lam : lam * (1/Real.Gamma (1-ν)) = 1 := by
    rw [hlamEq]; field_simp
  have h2lam : lam * (1/Real.Gamma (ν+1)) = Real.Gamma (1-ν)/Real.Gamma (ν+1) := by
    rw [hlamEq]
    ring
  have halg : KνR ν u / ((2:ℝ)^(ν-1) * Real.Gamma ν * Real.rpow u (-ν))
        - 1 + Real.rpow (u/2) (2*ν) * (Real.Gamma (1-ν)/Real.Gamma (ν+1))
      = lam * ((I1 ν u - 1/Real.Gamma (1-ν))
          - Real.rpow (u/2) (2*ν) * (I2 ν u - 1/Real.Gamma (ν+1))) := by
    rw [hdiv']
    linear_combination h1lam - Real.rpow (u/2) (2*ν) * h2lam
  rw [halg]
  have hb1 : |I1 ν u - 1/Real.Gamma (1-ν)| ≤ |C1| * u^2 :=
    le_trans h1 (mul_le_mul_of_nonneg_right (le_abs_self C1) (sq_nonneg u))
  have hb2 : |I2 ν u - 1/Real.Gamma (ν+1)| ≤ |C2| * u^2 :=
    le_trans h2 (mul_le_mul_of_nonneg_right (le_abs_self C2) (sq_nonneg u))
  have hb2' : Real.rpow (u/2) (2*ν) * |I2 ν u - 1/Real.Gamma (ν+1)| ≤ |C2| * u^2 := by
    have h2nonneg : 0 ≤ |I2 ν u - 1/Real.Gamma (ν+1)| := abs_nonneg _
    calc Real.rpow (u/2) (2*ν) * |I2 ν u - 1/Real.Gamma (ν+1)|
        ≤ 1 * |I2 ν u - 1/Real.Gamma (ν+1)| :=
          mul_le_mul_of_nonneg_right hwle' h2nonneg
      _ = |I2 ν u - 1/Real.Gamma (ν+1)| := one_mul _
      _ ≤ |C2| * u^2 := hb2
  have hsum : |I1 ν u - 1/Real.Gamma (1-ν)|
      + Real.rpow (u/2) (2*ν) * |I2 ν u - 1/Real.Gamma (ν+1)|
      ≤ (|C1| + |C2|) * u^2 := by
    nlinarith [hb1, hb2', sq_nonneg u]
  have hinner : |(I1 ν u - 1/Real.Gamma (1-ν))
      - Real.rpow (u/2) (2*ν) * (I2 ν u - 1/Real.Gamma (ν+1))|
      ≤ (|C1| + |C2|) * u^2 := by
    have hstep : |(I1 ν u - 1/Real.Gamma (1-ν))
        - Real.rpow (u/2) (2*ν) * (I2 ν u - 1/Real.Gamma (ν+1))|
        ≤ |I1 ν u - 1/Real.Gamma (1-ν)|
          + |Real.rpow (u/2) (2*ν) * (I2 ν u - 1/Real.Gamma (ν+1))| :=
      abs_sub _ _
    have hstep2 : |Real.rpow (u/2) (2*ν) * (I2 ν u - 1/Real.Gamma (ν+1))|
        = Real.rpow (u/2) (2*ν) * |I2 ν u - 1/Real.Gamma (ν+1)| := by
      rw [abs_mul, abs_of_nonneg hwneg']
    rw [hstep2] at hstep
    exact le_trans hstep hsum
  calc |lam * ((I1 ν u - 1/Real.Gamma (1-ν))
        - Real.rpow (u/2) (2*ν) * (I2 ν u - 1/Real.Gamma (ν+1)))|
      = |lam| * |(I1 ν u - 1/Real.Gamma (1-ν))
          - Real.rpow (u/2) (2*ν) * (I2 ν u - 1/Real.Gamma (ν+1))| := abs_mul _ _
    _ ≤ |lam| * ((|C1| + |C2|) * u^2) :=
        mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    _ = (|2 * ((Real.pi/2) / Real.sin (Real.pi*ν)) / Real.Gamma ν| * (|C1| + |C2|)) * u^2 := by
        rw [hlam]; ring

end BesselExpansion
end GKP

open Filter
open scoped Topology BigOperators

namespace GKP
namespace BesselExpansion

theorem HGF_deriv_analytic (b : ℂ) (x : ℂ) : AnalyticAt ℂ (deriv (HGF b)) x :=
  (Complex.analyticAt_regularizedHGFun_zero (b := {b}) x).deriv

theorem HGF_deriv_continuousAt (b : ℂ) : ContinuousAt (deriv (HGF b)) 0 :=
  (HGF_deriv_analytic b 0).continuousAt

theorem HGF_deriv_eventually_bounded (b : ℂ) :
    ∃ C : ℝ, ∀ᶠ x : ℂ in 𝓝 0, ‖deriv (HGF b) x‖ ≤ C := by
  have hcont := HGF_deriv_continuousAt b
  refine ⟨‖deriv (HGF b) 0‖ + 1, ?_⟩
  have hb : ∀ᶠ x : ℂ in 𝓝 (0:ℂ), deriv (HGF b) x ∈ Metric.closedBall (deriv (HGF b) 0) 1 :=
    hcont.eventually (Metric.closedBall_mem_nhds _ (by norm_num))
  filter_upwards [hb] with x hx
  have hd : dist (deriv (HGF b) x) (deriv (HGF b) 0) ≤ 1 := Metric.mem_closedBall.mp hx
  rw [dist_eq_norm] at hd
  calc ‖deriv (HGF b) x‖
      = ‖(deriv (HGF b) x - deriv (HGF b) 0) + deriv (HGF b) 0‖ := by ring_nf
    _ ≤ ‖deriv (HGF b) x - deriv (HGF b) 0‖ + ‖deriv (HGF b) 0‖ := norm_add_le _ _
    _ ≤ 1 + ‖deriv (HGF b) 0‖ := by linarith
    _ = ‖deriv (HGF b) 0‖ + 1 := by ring

theorem HGF_deriv_slope_bounded (b : ℂ) :
    ∃ C : ℝ, ∀ᶠ x : ℂ in 𝓝[≠] (0:ℂ),
      ‖(deriv (HGF b) x - deriv (HGF b) 0) / x‖ ≤ C := by
  have hdiff : DifferentiableAt ℂ (deriv (HGF b)) 0 :=
    (HGF_deriv_analytic b 0).differentiableAt
  have hslope : Tendsto (fun x : ℂ => (deriv (HGF b) x - deriv (HGF b) 0) / x)
      (𝓝[≠] (0:ℂ)) (𝓝 (deriv (deriv (HGF b)) 0)) := by
    have h : HasDerivAt (deriv (HGF b)) (deriv (deriv (HGF b)) 0) 0 := hdiff.hasDerivAt
    have hfun : (fun x : ℂ => (deriv (HGF b) x - deriv (HGF b) 0) / x)
        = slope (deriv (HGF b)) 0 := by
      funext x
      simp [slope, sub_zero, div_eq_mul_inv, smul_eq_mul, mul_comm]
    rw [hfun]
    exact h.tendsto_slope
  refine ⟨‖deriv (deriv (HGF b)) 0‖ + 1, ?_⟩
  have hb : ∀ᶠ x : ℂ in 𝓝[≠] (0:ℂ),
      (deriv (HGF b) x - deriv (HGF b) 0) / x ∈
        Metric.closedBall (deriv (deriv (HGF b)) 0) 1 :=
    hslope.eventually (Metric.closedBall_mem_nhds _ (by norm_num))
  filter_upwards [hb] with x hx
  have hd : dist ((deriv (HGF b) x - deriv (HGF b) 0) / x) (deriv (deriv (HGF b)) 0) ≤ 1 :=
    Metric.mem_closedBall.mp hx
  rw [dist_eq_norm] at hd
  calc ‖(deriv (HGF b) x - deriv (HGF b) 0) / x‖
      = ‖((deriv (HGF b) x - deriv (HGF b) 0) / x - deriv (deriv (HGF b)) 0)
          + deriv (deriv (HGF b)) 0‖ := by ring_nf
    _ ≤ ‖(deriv (HGF b) x - deriv (HGF b) 0) / x - deriv (deriv (HGF b)) 0‖
          + ‖deriv (deriv (HGF b)) 0‖ := norm_add_le _ _
    _ ≤ 1 + ‖deriv (deriv (HGF b)) 0‖ := by linarith
    _ = ‖deriv (deriv (HGF b)) 0‖ + 1 := by ring

lemma hasDerivAt_arg {u : ℝ} :
    HasDerivAt (fun v : ℝ => v^2/4) (u/2) u := by
  have h1 : HasDerivAt (fun v : ℝ => v^2) (2*u) u := by
    simpa using hasDerivAt_pow 2 u
  have h2 : HasDerivAt (fun v : ℝ => v^2/4) ((2*u)/4) u := h1.div_const 4
  simpa [show (2*u)/4 = u/2 by ring] using h2

theorem hasDerivAt_I2 {μ : ℝ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => I2 μ v)
      ((deriv (HGF ((μ:ℂ)+1)) (((u^2/4 : ℝ) : ℂ))).re * (u/2)) u := by
  set b : ℂ := (μ:ℂ) + 1 with hb
  set xfun : ℝ → ℝ := fun v => v^2/4 with hxfun
  have hx : HasDerivAt xfun (u/2) u := hasDerivAt_arg
  have hx0 : xfun u = u^2/4 := rfl
  
  have hcast : HasDerivAt (fun v : ℝ => (xfun v : ℂ)) ((u/2 : ℝ) : ℂ) u := by
    have := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hx
    exact this
  have hF : DifferentiableAt ℂ (HGF b) (xfun u : ℂ) :=
    (Complex.analyticAt_regularizedHGFun_zero (b := {b}) _).differentiableAt
  have hcomp : HasDerivAt (fun v : ℝ => HGF b (xfun v : ℂ))
      (deriv (HGF b) (xfun u : ℂ) * ((u/2 : ℝ) : ℂ)) u :=
    hF.hasDerivAt.comp u hcast
  have hre : HasDerivAt (fun v : ℝ => (HGF b (xfun v : ℂ)).re)
      ((deriv (HGF b) (xfun u : ℂ)).re * (u/2)) u := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
    have hval : Complex.reCLM (deriv (HGF b) (xfun u : ℂ) * ((u/2 : ℝ) : ℂ))
        = (deriv (HGF b) (xfun u : ℂ)).re * (u/2) := by
      simp [Complex.mul_re]
    rw [hval] at this
    exact this
  have hxval : (xfun u : ℂ) = (((u^2/4 : ℝ) : ℂ)) := by rw [hx0]
  rw [hxval] at hre
  refine hre.congr_of_eventuallyEq ?_
  have hopen : ∀ᶠ v : ℝ in 𝓝 u, 0 < v := isOpen_Ioi.mem_nhds hu
  filter_upwards [hopen] with v hv
  exact I2_eq_re_HGF hv

theorem I2_deriv_bound (μ : ℝ) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      |deriv (fun v : ℝ => I2 μ v) u| ≤ C * u := by
  obtain ⟨C0, hC0⟩ := HGF_deriv_eventually_bounded ((μ:ℂ)+1)
  refine ⟨C0/2, ?_⟩
  have hx : Tendsto (fun u : ℝ => (((u^2/4 : ℝ)) : ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    arg_tendsto_zero
  have hb : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      ‖deriv (HGF ((μ:ℂ)+1)) (((u^2/4 : ℝ) : ℂ))‖ ≤ C0 :=
    hx.eventually hC0
  filter_upwards [hb, self_mem_nhdsWithin] with u hb' hu
  have hu' : (0:ℝ) < u := by simpa using hu
  rw [(hasDerivAt_I2 (μ := μ) hu').deriv]
  have hre : |(deriv (HGF ((μ:ℂ)+1)) (((u^2/4 : ℝ) : ℂ))).re|
      ≤ ‖deriv (HGF ((μ:ℂ)+1)) (((u^2/4 : ℝ) : ℂ))‖ :=
    Complex.abs_re_le_norm _
  calc |(deriv (HGF ((μ:ℂ)+1)) (((u^2/4 : ℝ) : ℂ))).re * (u/2)|
      = |(deriv (HGF ((μ:ℂ)+1)) (((u^2/4 : ℝ) : ℂ))).re| * (u/2) := by
        rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < u/2)]
    _ ≤ ‖deriv (HGF ((μ:ℂ)+1)) (((u^2/4 : ℝ) : ℂ))‖ * (u/2) :=
        mul_le_mul_of_nonneg_right hre (by linarith)
    _ ≤ C0 * (u/2) := mul_le_mul_of_nonneg_right hb' (by linarith)
    _ = C0/2 * u := by ring

theorem I1_deriv_bound (ν : ℝ) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      |deriv (fun v : ℝ => I1 ν v) u| ≤ C * u := by
  obtain ⟨C, hC⟩ := I2_deriv_bound (-ν)
  refine ⟨C, ?_⟩
  have hfun : (fun v : ℝ => I1 ν v) = (fun v : ℝ => I2 (-ν) v) := rfl
  filter_upwards [hC] with u hu
  rw [hfun]
  exact hu

end BesselExpansion
end GKP

namespace GKP
namespace Bessel

noncomputable def besselRes (ν : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  u^2 * deriv (deriv g) u + u * deriv g u - (u^2 + ν^2) * g u

noncomputable def fOf (k : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := fun z => z^2 * g (k*z)

lemma differentiableAt_comp_mul_const (g : ℝ → ℝ) (hg : Differentiable ℝ g) (k z : ℝ) :
    DifferentiableAt ℝ (fun w : ℝ => g (k*w)) z := by
  have hf : DifferentiableAt ℝ (fun w : ℝ => k*w) z := by fun_prop
  have h := DifferentiableAt.comp (f := fun w : ℝ => k*w) (x := z) (hg (k*z)) hf
  exact h

lemma deriv_comp_mul_const (g : ℝ → ℝ) (hg : Differentiable ℝ g) (k z : ℝ) :
    deriv (fun w : ℝ => g (k*w)) z = k * deriv g (k*z) := by
  have hlin : DifferentiableAt ℝ (fun w : ℝ => k*w) z := by fun_prop
  have hdc : deriv (g ∘ (fun w : ℝ => k*w)) z
      = deriv g (k*z) * deriv (fun w : ℝ => k*w) z :=
    deriv_comp (h₂ := g) (h := fun w : ℝ => k*w) (x := z) (hg (k*z)) hlin
  have hd : deriv (fun w : ℝ => k*w) z = k := by
    rw [deriv_const_mul_field (u := k)]
    simp
  have hcomp : (fun w : ℝ => g (k*w)) = g ∘ (fun w : ℝ => k*w) := rfl
  rw [hcomp, hdc, hd]
  ring

lemma deriv_fOf (g : ℝ → ℝ) (hg : Differentiable ℝ g) (k z : ℝ) :
    deriv (fOf k g) z = 2*z * g (k*z) + z^2 * (k * deriv g (k*z)) := by
  have hdiff1 : DifferentiableAt ℝ (fun w : ℝ => w^2) z := by fun_prop
  have hdiff2 : DifferentiableAt ℝ (fun w : ℝ => g (k*w)) z :=
    differentiableAt_comp_mul_const g hg k z
  have hfun : fOf k g = (fun w : ℝ => w^2) * (fun w : ℝ => g (k*w)) := rfl
  rw [hfun, deriv_mul hdiff1 hdiff2, deriv_pow_field, deriv_comp_mul_const g hg k z]
  ring

lemma deriv2_fOf (g : ℝ → ℝ) (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (k z : ℝ) :
    deriv (deriv (fOf k g)) z
      = 2*g (k*z) + 4*z*k*deriv g (k*z) + z^2*k^2*deriv (deriv g) (k*z) := by
  have hfun : deriv (fOf k g) = (fun w : ℝ => 2*w*g (k*w) + w^2*(k*deriv g (k*w))) :=
    funext (fun w => deriv_fOf g hg k w)
  rw [hfun]
  have hd1 : DifferentiableAt ℝ (fun w : ℝ => 2*w) z := by fun_prop
  have hd2 : DifferentiableAt ℝ (fun w : ℝ => g (k*w)) z :=
    differentiableAt_comp_mul_const g hg k z
  have hd3 : DifferentiableAt ℝ (fun w : ℝ => w^2) z := by fun_prop
  have hd4 : DifferentiableAt ℝ (fun w : ℝ => deriv g (k*w)) z :=
    differentiableAt_comp_mul_const (deriv g) hg' k z
  have hd5 : DifferentiableAt ℝ (fun w : ℝ => k*deriv g (k*w)) z := hd4.const_mul k
  change deriv ((fun w : ℝ => 2*w) * (fun w : ℝ => g (k*w))
        + (fun w : ℝ => w^2) * (fun w : ℝ => k*deriv g (k*w))) z = _
  rw [deriv_add (hd1.mul hd2) (hd3.mul hd5), deriv_mul hd1 hd2, deriv_mul hd3 hd5]
  have hA : deriv (fun w : ℝ => 2*w) z = 2 := by
    rw [deriv_const_mul_field (u := (2:ℝ))]
    simp
  have hB : deriv (fun w : ℝ => g (k*w)) z = k * deriv g (k*z) :=
    deriv_comp_mul_const g hg k z
  have hC : deriv (fun w : ℝ => w^2) z = 2*z := by
    rw [deriv_pow_field]
    norm_num
  have hD : deriv (fun w : ℝ => k*deriv g (k*w)) z = k*(k*deriv (deriv g) (k*z)) := by
    rw [deriv_const_mul_field (u := k), deriv_comp_mul_const (deriv g) hg' k z]
  rw [hA, hB, hC, hD]
  ring

theorem bessel_reduction (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (ν k : ℝ) {z : ℝ} (hz : z ≠ 0) :
    Radial.radialEL k (ν^2 - 4) (fOf k g) z = besselRes ν g (k*z) := by
  have hf' : DifferentiableAt ℝ (deriv (fOf k g)) z := by
    have hfun : deriv (fOf k g) = (fun w : ℝ => 2*w*g (k*w) + w^2*(k*deriv g (k*w))) :=
      funext (fun w => deriv_fOf g hg k w)
    rw [hfun]
    have hd1 : DifferentiableAt ℝ (fun w : ℝ => 2*w) z := by fun_prop
    have hd2 : DifferentiableAt ℝ (fun w : ℝ => g (k*w)) z :=
      differentiableAt_comp_mul_const g hg k z
    have hd3 : DifferentiableAt ℝ (fun w : ℝ => w^2) z := by fun_prop
    have hd4 : DifferentiableAt ℝ (fun w : ℝ => deriv g (k*w)) z :=
      differentiableAt_comp_mul_const (deriv g) hg' k z
    exact (hd1.mul hd2).add (hd3.mul (hd4.const_mul k))
  rw [Radial.radialEL_eq k (ν^2 - 4) (fOf k g) hz hf']
  rw [deriv_fOf g hg k z, deriv2_fOf g hg hg' k z]
  unfold besselRes fOf
  field_simp
  ring

theorem radial_solution_of_bessel (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (ν k : ℝ)
    (hBessel : ∀ u, besselRes ν g u = 0) :
    ∀ z : ℝ, z ≠ 0 → Radial.radialEL k (ν^2 - 4) (fOf k g) z = 0 := by
  intro z hz
  rw [bessel_reduction g hg hg' ν k hz, hBessel]

theorem bessel_of_radial (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (ν k : ℝ) (hk : k ≠ 0)
    (h : ∀ z : ℝ, z ≠ 0 → Radial.radialEL k (ν^2 - 4) (fOf k g) z = 0) :
    ∀ u : ℝ, u ≠ 0 → besselRes ν g u = 0 := by
  intro u hu
  have hz : u/k ≠ 0 := div_ne_zero hu hk
  have hval := h (u/k) hz
  rw [bessel_reduction g hg hg' ν k hz] at hval
  have hkz : k * (u/k) = u := by field_simp
  rwa [hkz] at hval

theorem massless_solution (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (k : ℝ)
    (hBessel : ∀ u, besselRes 2 g u = 0) :
    ∀ z : ℝ, z ≠ 0 → Radial.radialEL k 0 (fOf k g) z = 0 := by
  intro z hz
  have hν : (2:ℝ)^2 - 4 = 0 := by norm_num
  conv_lhs => rw [← hν]
  exact radial_solution_of_bessel g hg hg' 2 k hBessel z hz

theorem partialWave_solution (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (ℓ k : ℝ)
    (hBessel : ∀ u, besselRes (ℓ+2) g u = 0) :
    ∀ z : ℝ, z ≠ 0 → Radial.radialEL k (ℓ*(ℓ+4)) (fOf k g) z = 0 := by
  intro z hz
  have hν : (ℓ+2)^2 - 4 = ℓ*(ℓ+4) := by ring
  conv_lhs => rw [← hν]
  exact radial_solution_of_bessel g hg hg' (ℓ+2) k hBessel z hz

theorem massive_solution (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (mR k : ℝ)
    (hBessel : ∀ u, besselRes (Real.sqrt (4 + mR^2)) g u = 0) :
    ∀ z : ℝ, z ≠ 0 → Radial.radialEL k (mR^2) (fOf k g) z = 0 := by
  intro z hz
  have hν : (Real.sqrt (4 + mR^2))^2 - 4 = mR^2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  conv_lhs => rw [← hν]
  exact radial_solution_of_bessel g hg hg' (Real.sqrt (4 + mR^2)) k hBessel z hz

end Bessel
end GKP

namespace GKP
namespace FluxCoefficient

noncomputable def fluxModel (ν a k R : ℝ) : ℝ :=
  (2 - ν)/R^4
    + (a/R^4) * ((2*ν)*(k*R)^(2*ν)*Real.log (k*R) + (k*R)^(2*ν))
        / (1 + a*(k*R)^(2*ν)*Real.log (k*R))

noncomputable def aPartial (ℓ : ℕ) : ℝ :=
  (-1)^ℓ / ((2:ℝ)^(2*ℓ+3) * (Nat.factorial (ℓ+1) : ℝ) * (Nat.factorial (ℓ+2) : ℝ))

theorem partial_coefficient (ℓ : ℕ) :
    aPartial ℓ * (2 * ((ℓ:ℝ) + 2))
      = (-1)^ℓ / ((2:ℝ)^(2*ℓ+2) * ((Nat.factorial (ℓ+1) : ℝ))^2) := by
  unfold aPartial
  have hfac : (Nat.factorial (ℓ+2) : ℝ) = ((ℓ:ℝ) + 2) * (Nat.factorial (ℓ+1) : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hpow : (2:ℝ)^(2*ℓ+3) = 2 * (2:ℝ)^(2*ℓ+2) := by
    rw [show 2*ℓ+3 = (2*ℓ+2)+1 by ring, pow_succ]
    ring
  rw [hfac, hpow]
  have h2 : (2:ℝ) ≠ 0 := by norm_num
  have hf : (Nat.factorial (ℓ+1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (ℓ+1)
  have hℓ : ((ℓ:ℝ) + 2) ≠ 0 := by positivity
  field_simp

theorem massless_coefficient : aPartial 0 * (2 * ((0:ℝ) + 2)) = 1/4 := by
  norm_num [aPartial]

noncomputable def aMassive (ν : ℝ) : ℝ :=
  -((1/2:ℝ)^(2*ν)) * Real.Gamma (1-ν) / Real.Gamma (1+ν)

theorem massive_coefficient (ν : ℝ) (hν : ν ≠ 0) (hΓν : Real.Gamma ν ≠ 0) :
    aMassive ν * (2*ν)
      = -2 * ((1/2:ℝ)^(2*ν)) * Real.Gamma (1-ν) / Real.Gamma ν := by
  unfold aMassive
  have hG : Real.Gamma (1 + ν) = ν * Real.Gamma ν := by
    have h := Real.Gamma_add_one hν
    rwa [show ν + 1 = 1 + ν by ring] at h
  rw [hG]
  field_simp

end FluxCoefficient
end GKP

open scoped BigOperators

namespace GKP
namespace FluxDerivation

theorem flux_formula (K : ℝ → ℝ) (k R : ℝ) (_hR : R ≠ 0)
    (hK : DifferentiableAt ℝ K (k*R)) (hK0 : K (k*R) ≠ 0) :
    Correlator.fluxAt (fun z : ℝ => z^2 * K (k*z) / (R^2 * K (k*R))) R
      = 2/R^4 + (k/R^3) * (deriv K (k*R) / K (k*R)) := by
  have hcomp : DifferentiableAt ℝ (fun z : ℝ => K (k*z)) R :=
    DifferentiableAt.comp (f := fun z : ℝ => k*z) (x := R) hK (by fun_prop)
  have hsq : DifferentiableAt ℝ (fun z : ℝ => z^2) R := by fun_prop
  have hcompd : deriv (fun z : ℝ => K (k*z)) R = k * deriv K (k*R) := by
    have hdc := deriv_comp (h₂ := K) (h := fun z : ℝ => k*z) (x := R) hK (by fun_prop)
    change deriv (K ∘ (fun z : ℝ => k*z)) R = k * deriv K (k*R)
    rw [hdc]
    have hlin : deriv (fun z : ℝ => k*z) R = k := by
      rw [deriv_const_mul_field (u := k)]
      simp
    rw [hlin]
    ring
  have hder : deriv (fun z : ℝ => z^2 * K (k*z)) R
      = 2*R * K (k*R) + R^2 * (k * deriv K (k*R)) := by
    change deriv ((fun z : ℝ => z^2) * (fun z : ℝ => K (k*z))) R
      = 2*R * K (k*R) + R^2 * (k * deriv K (k*R))
    rw [deriv_mul hsq hcomp, hcompd, deriv_pow_field]
    ring
  have hc : R^2 * K (k*R) ≠ 0 := mul_ne_zero (pow_ne_zero 2 _hR) hK0
  have hfR : (fun z : ℝ => z^2 * K (k*z) / (R^2 * K (k*R))) R = 1 := by
    simp only
    exact div_self hc
  have hd : deriv (fun z : ℝ => z^2 * K (k*z) / (R^2 * K (k*R))) R
      = (2*R * K (k*R) + R^2 * (k * deriv K (k*R))) / (R^2 * K (k*R)) := by
    change deriv (fun z : ℝ => (z^2 * K (k*z)) * (R^2 * K (k*R))⁻¹) R
      = (2*R * K (k*R) + R^2 * (k * deriv K (k*R))) / (R^2 * K (k*R))
    rw [deriv_mul_const_field, hder]
    rw [div_eq_mul_inv]
  unfold Correlator.fluxAt
  rw [hfR, hd]
  have hK0' : K (R*k) ≠ 0 := by rwa [mul_comm]
  field_simp

noncomputable def Kint (n : ℕ) (A : ℝ) (z : ℝ) : ℝ :=
  (z^n)⁻¹ * (1 + A * z^(2*n) * Real.log z)

lemma deriv_Kint (n : ℕ) (A : ℝ) (hn : 0 < n) {z : ℝ} (hz : z ≠ 0) :
    deriv (Kint n A) z
      = (-(n:ℝ) * z^(n-1) * (z^(2*n))⁻¹) * (1 + A * z^(2*n) * Real.log z)
        + (z^n)⁻¹ * (A * (2*n * z^(2*n-1) * Real.log z + z^(2*n-1))) := by
  unfold Kint
  have hzn : DifferentiableAt ℝ (fun z : ℝ => z^n) z := by fun_prop
  have hinv : DifferentiableAt ℝ (fun z : ℝ => (z^n)⁻¹) z := hzn.inv (pow_ne_zero n hz)
  have hA2 : DifferentiableAt ℝ (fun z : ℝ => A * z^(2*n)) z := by
    exact (by fun_prop : DifferentiableAt ℝ (fun z : ℝ => z^(2*n)) z).const_mul A
  have hlog : DifferentiableAt ℝ (fun z : ℝ => Real.log z) z := Real.differentiableAt_log hz
  have hB : DifferentiableAt ℝ (fun z : ℝ => 1 + A * z^(2*n) * Real.log z) z :=
    (differentiableAt_const (1:ℝ)).add (hA2.mul hlog)
  have hd1 : deriv (fun z : ℝ => (z^n)⁻¹) z
      = -(n:ℝ) * z^(n-1) * (z^(2*n))⁻¹ := by
    have hd : deriv (fun z : ℝ => (z^n)⁻¹) z
        = deriv (fun u : ℝ => u⁻¹) (z^n) * deriv (fun z : ℝ => z^n) z := by
      change deriv ((fun u : ℝ => u⁻¹) ∘ (fun z : ℝ => z^n)) z = _
      exact deriv_comp (h₂ := fun u : ℝ => u⁻¹) (h := fun z : ℝ => z^n) (x := z)
        (differentiableAt_inv (pow_ne_zero n hz)) hzn
    rw [hd, deriv_inv, deriv_pow_field]
    rw [show (z^n)^2 = z^(2*n) by rw [pow_two, ← pow_add]; ring_nf]
    ring
  have hBfun : (fun z : ℝ => 1 + A * z^(2*n) * Real.log z)
      = (fun _ : ℝ => (1:ℝ)) + (fun z : ℝ => A * z^(2*n)) * (fun z : ℝ => Real.log z) := by
    ext z
    simp only [Pi.add_apply, Pi.mul_apply]
  have hdB : deriv (fun z : ℝ => 1 + A * z^(2*n) * Real.log z) z
      = A * (2*n * z^(2*n-1) * Real.log z + z^(2*n-1)) := by
    rw [hBfun]
    rw [deriv_add (differentiableAt_const (1:ℝ)) (hA2.mul hlog)]
    simp only [deriv_const]
    rw [deriv_mul hA2 hlog]
    rw [deriv_const_mul_field (u := A), deriv_pow_field, Real.deriv_log]
    push_cast
    have hz2 : z^(2*n) * z⁻¹ = z^(2*n-1) := by
      rw [show z^(2*n) = z^(2*n-1) * z by
        rw [← pow_succ]
        congr 1
        omega]
      field_simp
    have hAz : A * z^(2*n) * z⁻¹ = A * z^(2*n-1) := by
      rw [mul_assoc, hz2]
    rw [hAz]
    ring
  change deriv ((fun z : ℝ => (z^n)⁻¹) * (fun z : ℝ => 1 + A * z^(2*n) * Real.log z)) z
    = (-(n:ℝ) * z^(n-1) * (z^(2*n))⁻¹) * (1 + A * z^(2*n) * Real.log z)
      + (z^n)⁻¹ * (A * (2*n * z^(2*n-1) * Real.log z + z^(2*n-1)))
  rw [deriv_mul hinv hB, hd1, hdB]

theorem flux_int (n : ℕ) (A k R : ℝ) (hn : 0 < n) (hR : R ≠ 0) (hk : k ≠ 0)
    (hK0 : Kint n A (k*R) ≠ 0) :
    Correlator.fluxAt (fun z : ℝ => z^2 * Kint n A (k*z) / (R^2 * Kint n A (k*R))) R
      = 2/R^4 + (k/R^3) * (-(n:ℝ)/(k*R)
          + A*(2*n*(k*R)^(2*n-1)*Real.log (k*R) + (k*R)^(2*n-1))
              / (1 + A*(k*R)^(2*n)*Real.log (k*R))) := by
  have hKR : k * R ≠ 0 := mul_ne_zero hk hR
  have hKdiff : DifferentiableAt ℝ (Kint n A) (k*R) := by
    unfold Kint
    have h1 : DifferentiableAt ℝ (fun z : ℝ => (z^n)⁻¹) (k*R) :=
      (by fun_prop : DifferentiableAt ℝ (fun z : ℝ => z^n) (k*R)).inv (pow_ne_zero n hKR)
    have h2 : DifferentiableAt ℝ (fun z : ℝ => 1 + A * z^(2*n) * Real.log z) (k*R) := by
      have ha : DifferentiableAt ℝ (fun z : ℝ => A * z^(2*n)) (k*R) := by
        exact (by fun_prop : DifferentiableAt ℝ (fun z : ℝ => z^(2*n)) (k*R)).const_mul A
      have hb : DifferentiableAt ℝ (fun z : ℝ => Real.log z) (k*R) := Real.differentiableAt_log hKR
      exact (differentiableAt_const (1:ℝ)).add (ha.mul hb)
    exact h1.mul h2
  rw [flux_formula (Kint n A) k R hR hKdiff hK0]
  have hratio : deriv (Kint n A) (k*R) / Kint n A (k*R)
      = -(n:ℝ)/(k*R)
          + A*(2*n*(k*R)^(2*n-1)*Real.log (k*R) + (k*R)^(2*n-1))
              / (1 + A*(k*R)^(2*n)*Real.log (k*R)) := by
    set u := k*R with hu
    have hu0 : u ≠ 0 := by rw [hu]; exact hKR
    set w := u^n with hw
    have hw0 : w ≠ 0 := pow_ne_zero n hu0
    have h2n : u^(2*n) = w^2 := by
      rw [hw, show 2*n = n+n by ring, pow_add, pow_two]
    have hn1 : u^(n-1) = w / u := by
      rw [hw, show u^n = u^(n-1)*u by
        rw [← pow_succ]; congr 1; omega]
      field_simp
    have h2n1 : u^(2*n-1) = w^2 / u := by
      rw [← h2n]
      rw [show 2*n = (2*n-1)+1 by omega, pow_succ]
      field_simp
      congr 1
    rw [deriv_Kint n A hn hu0]
    unfold Kint
    rw [show u^n = w by rw [hw]]
    rw [h2n, hn1, h2n1]
    set D := 1 + A * w^2 * Real.log u with hD
    have hD0 : D ≠ 0 := by
      intro hDz
      apply hK0
      rw [hu]
      unfold Kint
      rw [show u^n = w by rw [hw], h2n, ← hD, hDz, mul_zero]
    field_simp
  rw [hratio]

noncomputable def Kmass (ν A : ℝ) (z : ℝ) : ℝ :=
  z^(-ν) - A * z^ν

lemma deriv_Kmass (ν A : ℝ) {z : ℝ} (hz : z ≠ 0) :
    deriv (Kmass ν A) z = -ν * z^(-ν-1) - A * (ν * z^(ν-1)) := by
  unfold Kmass
  have h1 : DifferentiableAt ℝ (fun z : ℝ => z^(-ν)) z :=
    Real.differentiableAt_rpow_const_of_ne (-ν) hz
  have h2 : DifferentiableAt ℝ (fun z : ℝ => z^ν) z :=
    Real.differentiableAt_rpow_const_of_ne ν hz
  change deriv ((fun z : ℝ => z^(-ν)) - (fun z : ℝ => A * z^ν)) z = _
  rw [deriv_sub h1 (h2.const_mul A)]
  rw [Real.deriv_rpow_const]
  rw [deriv_const_mul_field (u := A), Real.deriv_rpow_const]

theorem flux_massive_coefficient (ν : ℝ) (hν : ν ≠ 0) (hΓν : Real.Gamma ν ≠ 0) :
    -((1/2:ℝ)^(2*ν) * Real.Gamma (1-ν) / Real.Gamma (1+ν)) * (2*ν)
      = -2 * ((1/2:ℝ)^(2*ν)) * Real.Gamma (1-ν) / Real.Gamma ν := by
  have h := FluxCoefficient.massive_coefficient ν hν hΓν
  have ha : -(1/2:ℝ)^(2*ν) * Real.Gamma (1-ν) / Real.Gamma (1+ν)
      = FluxCoefficient.aMassive ν := by
    unfold FluxCoefficient.aMassive
    ring
  rw [show -((1/2:ℝ)^(2*ν) * Real.Gamma (1-ν) / Real.Gamma (1+ν)) * (2*ν)
      = (-(1/2:ℝ)^(2*ν) * Real.Gamma (1-ν) / Real.Gamma (1+ν)) * (2*ν) by ring]
  rw [ha]
  exact h

lemma Kmass_fac {ν A : ℝ} {u : ℝ} (hu : 0 < u) :
    Kmass ν A u = Real.rpow u (-ν) * (1 - A * Real.rpow u (2*ν)) := by
  have hμ : Real.rpow u (-ν) * Real.rpow u (2*ν) = Real.rpow u ν := by
    rw [show Real.rpow u (-ν) * Real.rpow u (2*ν) = Real.rpow u (-ν + 2*ν)
        from (Real.rpow_add hu (-ν) (2*ν)).symm]
    congr 1
    ring
  calc Kmass ν A u = Real.rpow u (-ν) - A * Real.rpow u ν := rfl
    _ = Real.rpow u (-ν) - A * (Real.rpow u (-ν) * Real.rpow u (2*ν)) := by rw [hμ]
    _ = Real.rpow u (-ν) * (1 - A * Real.rpow u (2*ν)) := by ring

theorem deriv_Kmass_ratio {ν A u : ℝ} (hu : 0 < u) (hK0 : Kmass ν A u ≠ 0) :
    deriv (Kmass ν A) u / Kmass ν A u
      = -ν/u - (2*ν*A*Real.rpow u (2*ν-1)) / (1 - A * Real.rpow u (2*ν)) := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  set A1 := Real.rpow u (-ν) with hA1
  set W := Real.rpow u (2*ν) with hW
  have hA1ne : A1 ≠ 0 := by rw [hA1]; exact ne_of_gt (Real.rpow_pos_of_pos hu (-ν))
  have hD : 1 - A*W ≠ 0 := by
    intro h
    exact hK0 (by rw [Kmass_fac hu, ← hA1, ← hW, h, mul_zero])
  have hν : Real.rpow u ν = A1 * W := by
    rw [hA1, hW]
    rw [show Real.rpow u (-ν) * Real.rpow u (2*ν) = Real.rpow u (-ν + 2*ν)
        from (Real.rpow_add hu (-ν) (2*ν)).symm]
    congr 1
    ring
  have hneg1 : Real.rpow u (-ν-1) = A1/u := by
    rw [hA1]
    simpa using Real.rpow_sub hu (-ν) 1
  have h2ν1 : Real.rpow u (2*ν-1) = W/u := by
    rw [hW]
    simpa using Real.rpow_sub hu (2*ν) 1
  have hν1 : Real.rpow u (ν-1) = (A1*W)/u := by
    rw [show Real.rpow u (ν-1) = Real.rpow u ν / u from by
      simpa using Real.rpow_sub hu ν 1]
    rw [hν]
  rw [h2ν1]
  rw [div_eq_iff hK0]
  rw [deriv_Kmass ν A hu0]
  unfold Kmass
  change -ν * Real.rpow u (-ν-1) - A * (ν * Real.rpow u (ν-1))
      = (-ν/u - 2*ν*A*(W/u)/(1-A*W)) * (Real.rpow u (-ν) - A * Real.rpow u ν)
  rw [← hA1, hν, hneg1, hν1]
  field_simp
  ring

theorem flux_massive (ν A k R : ℝ) (hR : R ≠ 0) (hk : k ≠ 0) (hkR : 0 < k*R)
    (hK0 : Kmass ν A (k*R) ≠ 0) :
    Correlator.fluxAt (fun z : ℝ => z^2 * Kmass ν A (k*z) / (R^2 * Kmass ν A (k*R))) R
      = 2/R^4 + (k/R^3) * (-ν/(k*R)
          - (2*ν*A*Real.rpow (k*R) (2*ν-1)) / (1 - A * Real.rpow (k*R) (2*ν))) := by
  have hKR : k * R ≠ 0 := mul_ne_zero hk hR
  have hKdiff : DifferentiableAt ℝ (Kmass ν A) (k*R) := by
    unfold Kmass
    exact (Real.differentiableAt_rpow_const_of_ne (-ν) hKR).sub
      ((Real.differentiableAt_rpow_const_of_ne ν hKR).const_mul A)
  rw [flux_formula (Kmass ν A) k R hR hKdiff hK0]
  rw [deriv_Kmass_ratio hkR hK0]

end FluxDerivation
end GKP

open scoped Topology BigOperators

namespace GKP
namespace BesselInterface

structure BesselKData (ν : ℝ) where
  
  K : ℝ → ℝ
  
  smooth : Differentiable ℝ K
  
  smooth' : Differentiable ℝ (deriv K)
  
  bessel : ∀ u, 0 < u → Bessel.besselRes ν K u = 0
  
  remainder : ℝ → ℝ
  expansion : ∀ u, 0 < u →
    K u = (2:ℝ)^(ν-1) * Real.Gamma ν * u^(-ν)
        * (1 - (u/2)^(2*ν) * (Real.Gamma (1-ν)/Real.Gamma (1+ν)))
      + u^(-ν) * (u^2) * remainder u

theorem radial_solution {ν : ℝ} (data : BesselKData ν) (k : ℝ)
    (hBessel : ∀ u : ℝ, Bessel.besselRes ν data.K u = 0) :
    ∀ z : ℝ, z ≠ 0 → Radial.radialEL k (ν^2 - 4) (Bessel.fOf k data.K) z = 0 :=
  Bessel.radial_solution_of_bessel data.K data.smooth data.smooth' ν k hBessel

theorem massless_radial_solution (data : BesselKData 2) (k : ℝ)
    (hBessel : ∀ u : ℝ, Bessel.besselRes 2 data.K u = 0) :
    ∀ z : ℝ, z ≠ 0 → Radial.radialEL k 0 (Bessel.fOf k data.K) z = 0 :=
  Bessel.massless_solution data.K data.smooth data.smooth' k hBessel

theorem partialWave_radial_solution {ℓ : ℝ} (data : BesselKData (ℓ+2)) (k : ℝ)
    (hBessel : ∀ u : ℝ, Bessel.besselRes (ℓ+2) data.K u = 0) :
    ∀ z : ℝ, z ≠ 0 → Radial.radialEL k (ℓ*(ℓ+4)) (Bessel.fOf k data.K) z = 0 :=
  Bessel.partialWave_solution data.K data.smooth data.smooth' ℓ k hBessel

theorem massive_radial_solution {mR : ℝ}
    (data : BesselKData (Real.sqrt (4 + mR^2))) (k : ℝ)
    (hBessel : ∀ u : ℝ, Bessel.besselRes (Real.sqrt (4 + mR^2)) data.K u = 0) :
    ∀ z : ℝ, z ≠ 0 → Radial.radialEL k (mR^2) (Bessel.fOf k data.K) z = 0 :=
  Bessel.massive_solution data.K data.smooth data.smooth' mR k hBessel

theorem flux_formula {ν : ℝ} (data : BesselKData ν) (k R : ℝ) (hR : R ≠ 0)
    (hKR : data.K (k*R) ≠ 0) :
    Correlator.fluxAt
        (fun z : ℝ => z^2 * data.K (k*z) / (R^2 * data.K (k*R))) R
      = 2/R^4 + (k/R^3) * (deriv data.K (k*R) / data.K (k*R)) := by
  have hdiff : DifferentiableAt ℝ data.K (k*R) := data.smooth (k*R)
  exact FluxDerivation.flux_formula data.K k R hR hdiff hKR

end BesselInterface
end GKP

open Complex

namespace GKP
namespace BesselExpansion

theorem HGF_coeff_ne_zero {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} n ≠ 0 := by
  intro h
  rw [Complex.regularizedHGFunCoeff_eq_zero_iff] at h
  rcases h with ⟨j, hj, k, hk, hjk⟩ | ⟨j, hj, m, hm⟩
  · simp at hj
  · simp at hj
    subst hj
    have hre : ν + 1 + n = -(m : ℝ) := by
      have := congrArg Complex.re hm
      simpa using this
    have hn : (0:ℝ) ≤ n := by positivity
    have hm0 : (0:ℝ) ≤ m := by positivity
    nlinarith

theorem HGF_coeff_recurrence {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    ((n : ℂ) + 1) * ((ν:ℂ) + 1 + n)
        * Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} (n+1)
      = Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} n := by
  have hC : Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} n ≠ 0 := HGF_coeff_ne_zero hν n
  have h := Complex.regularizedHGFunCoeff_add_one_div_self
    (a := 0) (b := {(ν:ℂ)+1}) (n := n) hC
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, one_div] at h
  rw [div_eq_iff hC] at h
  have hden : ((ν:ℂ) + 1 + n) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    have hn : (0:ℝ) ≤ n := by positivity
    nlinarith
  have hnp : ((n : ℂ) + 1) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    have hn : (0:ℝ) ≤ n := by positivity
    nlinarith
  rw [h]
  field_simp [hden, hnp]

noncomputable def hgfSeries (ν : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  Complex.regularizedHGFunSeries 0 {(ν:ℂ)+1}

theorem hgf_hasFPowerSeries (ν : ℝ) :
    HasFPowerSeriesOnBall (Complex.regularizedHGFun 0 {(ν:ℂ)+1}) (hgfSeries ν) 0 ⊤ := by
  have h : 0 < (hgfSeries ν).radius := by
    rw [show (hgfSeries ν).radius = ⊤ from Complex.radius_regularizedHGFunSeries_zero_eq_top]
    simp
  have hfps := (hgfSeries ν).hasFPowerSeriesOnBall h
  change HasFPowerSeriesOnBall (hgfSeries ν).sum (hgfSeries ν) 0 ⊤
  rwa [show (hgfSeries ν).radius = ⊤ from Complex.radius_regularizedHGFunSeries_zero_eq_top] at hfps

noncomputable def hgfDerivSeries (ν : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).compFormalMultilinearSeries (hgfSeries ν).derivSeries

theorem hgf_deriv_hasFPowerSeries (ν : ℝ) :
    HasFPowerSeriesOnBall (deriv (Complex.regularizedHGFun 0 {(ν:ℂ)+1}))
      (hgfDerivSeries ν) 0 ⊤ := by
  have hF := hgf_hasFPowerSeries ν
  have hF' := hF.fderiv
  have h1 := (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).comp_hasFPowerSeriesOnBall hF'
  convert h1 using 1
  · funext x
    exact fderiv_apply_one_eq_deriv
  · rfl

theorem hgfDerivSeries_coeff (ν : ℝ) (n : ℕ) :
    (hgfDerivSeries ν).coeff n
      = ((n:ℂ)+1) * Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} (n+1) := by
  rw [show (hgfDerivSeries ν).coeff n = (hgfSeries ν).derivSeries.coeff n 1 from rfl]
  rw [FormalMultilinearSeries.derivSeries_coeff_one]
  simp [hgfSeries]

noncomputable def hgfDeriv2Series (ν : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).compFormalMultilinearSeries (hgfDerivSeries ν).derivSeries

theorem hgf_deriv2_hasFPowerSeries (ν : ℝ) :
    HasFPowerSeriesOnBall (deriv (deriv (Complex.regularizedHGFun 0 {(ν:ℂ)+1})))
      (hgfDeriv2Series ν) 0 ⊤ := by
  have hF := hgf_deriv_hasFPowerSeries ν
  have hF' := hF.fderiv
  have h1 := (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).comp_hasFPowerSeriesOnBall hF'
  convert h1 using 1
  · funext x
    exact fderiv_apply_one_eq_deriv
  · rfl

theorem hgfDeriv2Series_coeff (ν : ℝ) (n : ℕ) :
    (hgfDeriv2Series ν).coeff n
      = ((n:ℂ)+1) * ((n:ℂ)+2) * Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} (n+2) := by
  rw [show (hgfDeriv2Series ν).coeff n = (hgfDerivSeries ν).derivSeries.coeff n 1 from rfl]
  rw [FormalMultilinearSeries.derivSeries_coeff_one]
  rw [hgfDerivSeries_coeff]
  push_cast
  ring

lemma scalarSeries_apply (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) (z : ℂ) :
    p n (fun _ => z) = z^n * p.coeff n := by
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem HGF_ode_aux_zero (ν : ℝ) (hν : 0 < ν) :
    ((ν:ℂ)+1) * Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} 1
      - Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} 0 = 0 := by
  have h := HGF_coeff_recurrence (ν := ν) hν 0
  have h' : ((ν:ℂ)+1) * Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} 1
      = Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} 0 := by
    simpa using h
  linear_combination h'

theorem HGF_ode_aux_succ (ν : ℝ) (hν : 0 < ν) (n : ℕ) (z : ℂ) :
    z^(n+1) * (hgfDeriv2Series ν).coeff n
      + ((ν:ℂ)+1) * (z^(n+1) * (hgfDerivSeries ν).coeff (n+1))
      - z^(n+1) * (hgfSeries ν).coeff (n+1) = 0 := by
  have hc2 : (hgfDeriv2Series ν).coeff n
      = ((n:ℂ)+1) * ((n:ℂ)+2) * Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} (n+2) :=
    hgfDeriv2Series_coeff ν n
  have hc1 : (hgfDerivSeries ν).coeff (n+1)
      = ((n:ℂ)+2) * Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} (n+2) := by
    rw [hgfDerivSeries_coeff]
    have h1 : ((↑(n+1):ℂ)+1) = (↑n+2) := by push_cast; ring
    have h2 : ((n+1)+1 : ℕ) = n+2 := rfl
    rw [h1, h2]
  have hc0 : (hgfSeries ν).coeff (n+1)
      = Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} (n+1) := by
    simp [hgfSeries]
  have hrec := HGF_coeff_recurrence (ν := ν) hν (n+1)
  have hrec' : ((n:ℂ)+2) * (((ν:ℂ)+1) + ((n:ℂ)+1))
        * Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} (n+2)
      = Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} (n+1) := by
    have hidx : ((n+1)+1 : ℕ) = n+2 := rfl
    rw [hidx] at hrec
    push_cast at hrec ⊢
    convert hrec using 2 <;> ring
  rw [hc2, hc1, hc0]
  linear_combination (z^(n+1)) * hrec'

theorem HGF_ode (ν : ℝ) (hν : 0 < ν) (z : ℂ) :
    z * deriv (deriv (Complex.regularizedHGFun 0 {(ν:ℂ)+1})) z
      + ((ν:ℂ)+1) * deriv (Complex.regularizedHGFun 0 {(ν:ℂ)+1}) z
      - Complex.regularizedHGFun 0 {(ν:ℂ)+1} z = 0 := by
  have h0 := (hgf_hasFPowerSeries ν).hasSum (y := z) (by simp)
  have h1 := (hgf_deriv_hasFPowerSeries ν).hasSum (y := z) (by simp)
  have h2 := (hgf_deriv2_hasFPowerSeries ν).hasSum (y := z) (by simp)
  simp only [scalarSeries_apply] at h0 h1 h2
  set g : ℕ → ℂ := fun n => if n = 0 then 0 else z^n * (hgfDeriv2Series ν).coeff (n-1) with hg
  have hshift : HasSum (fun n => g (n+1))
      (z * deriv (deriv (Complex.regularizedHGFun 0 {(ν:ℂ)+1})) (0+z)) := by
    have hm := h2.mul_left z
    refine hm.congr_fun ?_
    intro n
    simp only [g, Nat.succ_ne_zero, ite_false]
    rw [Nat.succ_sub_one, pow_succ]
    ring
  have hZ : HasSum g (z * deriv (deriv (Complex.regularizedHGFun 0 {(ν:ℂ)+1})) (0+z)) := by
    have := (hasSum_nat_add_iff (f := g) 1).mp hshift
    simpa [g] using this
  have hB : HasSum (fun n => ((ν:ℂ)+1) * (z^n * (hgfDerivSeries ν).coeff n))
      (((ν:ℂ)+1) * deriv (Complex.regularizedHGFun 0 {(ν:ℂ)+1}) (0+z)) := h1.mul_left _
  have hsum := (hZ.add hB).sub h0
  have hseq : (fun n => g n + ((ν:ℂ)+1) * (z^n * (hgfDerivSeries ν).coeff n)
        - z^n * (hgfSeries ν).coeff n) = fun _ => 0 := by
    funext n
    rcases n with _ | n
    · simpa [g, hgfSeries, hgfDerivSeries_coeff] using HGF_ode_aux_zero ν hν
    · simpa [g, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one] using HGF_ode_aux_succ ν hν n z
  rw [hseq] at hsum
  have hzero : HasSum (fun _ : ℕ => (0:ℂ)) 0 := hasSum_zero
  simpa using (hzero.unique hsum).symm

theorem HGF_coeff_real (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    ∃ c : ℝ, Complex.regularizedHGFunCoeff 0 {(ν:ℂ)+1} n = (c:ℂ) := by
  refine ⟨(n.factorial : ℝ)⁻¹ * (Real.Gamma (ν + 1 + n))⁻¹, ?_⟩
  unfold Complex.regularizedHGFunCoeff
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, Nat.cast_add, Nat.cast_one]
  rw [show ((ν:ℂ) + 1 + n) = ((ν + 1 + n : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.Gamma_ofReal]
  push_cast
  ring

theorem HGF_coeff_ne_zero_gen (σ : ℝ) (n : ℕ)
    (hσ : ∀ m : ℕ, σ ≠ -(1 + (n:ℝ) + m)) :
    Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} n ≠ 0 := by
  intro h
  rw [Complex.regularizedHGFunCoeff_eq_zero_iff] at h
  rcases h with ⟨j, hj, k, hk, hjk⟩ | ⟨j, hj, m, hm⟩
  · simp at hj
  · simp at hj
    subst hj
    have hre : (σ:ℝ) + 1 + n = -(m : ℝ) := by
      have := congrArg Complex.re hm
      simpa using this
    apply hσ m
    linarith

theorem HGF_coeff_recurrence_gen (σ : ℝ) (n : ℕ)
    (hσ : ∀ k m : ℕ, σ ≠ -(1 + (k:ℝ) + m)) :
    ((n : ℂ) + 1) * ((σ:ℂ) + 1 + n)
        * Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} (n+1)
      = Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} n := by
  have hC : Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} n ≠ 0 :=
    HGF_coeff_ne_zero_gen σ n (fun m => hσ n m)
  have hden : ((σ:ℂ) + 1 + n) ≠ 0 := by
    intro h0
    have hre : (σ:ℝ) + 1 + n = 0 := by
      have := congrArg Complex.re h0
      simpa using this
    exact hσ n 0 (by push_cast at hre ⊢; linarith)
  have hnp : ((n : ℂ) + 1) ≠ 0 := by
    intro h0
    have hre : (n:ℝ) + 1 = 0 := by
      have := congrArg Complex.re h0
      simpa using this
    have hn : (0:ℝ) ≤ n := by positivity
    linarith
  have h := Complex.regularizedHGFunCoeff_add_one_div_self
    (a := 0) (b := {(σ:ℂ)+1}) (n := n) hC
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
    Multiset.prod_singleton, one_div] at h
  rw [div_eq_iff hC] at h
  rw [h]
  field_simp [hden, hnp]

theorem HGF_ode_aux_gen_zero (σ : ℝ) (hσ : ∀ k m : ℕ, σ ≠ -(1 + (k:ℝ) + m)) :
    ((σ:ℂ)+1) * Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} 1
      - Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} 0 = 0 := by
  have h := HGF_coeff_recurrence_gen σ 0 hσ
  have h' : ((σ:ℂ)+1) * Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} 1
      = Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} 0 := by
    simpa using h
  linear_combination h'

theorem HGF_ode_aux_gen_succ (σ : ℝ) (hσ : ∀ k m : ℕ, σ ≠ -(1 + (k:ℝ) + m)) (n : ℕ) (z : ℂ) :
    z^(n+1) * (hgfDeriv2Series σ).coeff n
      + ((σ:ℂ)+1) * (z^(n+1) * (hgfDerivSeries σ).coeff (n+1))
      - z^(n+1) * (hgfSeries σ).coeff (n+1) = 0 := by
  have hc2 : (hgfDeriv2Series σ).coeff n
      = ((n:ℂ)+1) * ((n:ℂ)+2) * Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} (n+2) :=
    hgfDeriv2Series_coeff σ n
  have hc1 : (hgfDerivSeries σ).coeff (n+1)
      = ((n:ℂ)+2) * Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} (n+2) := by
    rw [hgfDerivSeries_coeff]
    have h1 : ((↑(n+1):ℂ)+1) = (↑n+2) := by push_cast; ring
    have h2 : ((n+1)+1 : ℕ) = n+2 := rfl
    rw [h1, h2]
  have hc0 : (hgfSeries σ).coeff (n+1)
      = Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} (n+1) := by
    simp [hgfSeries]
  have hrec := HGF_coeff_recurrence_gen σ (n+1) hσ
  have hrec' : ((n:ℂ)+2) * (((σ:ℂ)+1) + ((n:ℂ)+1))
        * Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} (n+2)
      = Complex.regularizedHGFunCoeff 0 {(σ:ℂ)+1} (n+1) := by
    have hidx : ((n+1)+1 : ℕ) = n+2 := rfl
    rw [hidx] at hrec
    push_cast at hrec ⊢
    convert hrec using 2 <;> ring
  rw [hc2, hc1, hc0]
  linear_combination (z^(n+1)) * hrec'

theorem HGF_ode_gen (σ : ℝ) (hσ : ∀ k m : ℕ, σ ≠ -(1 + (k:ℝ) + m)) (z : ℂ) :
    z * deriv (deriv (Complex.regularizedHGFun 0 {(σ:ℂ)+1})) z
      + ((σ:ℂ)+1) * deriv (Complex.regularizedHGFun 0 {(σ:ℂ)+1}) z
      - Complex.regularizedHGFun 0 {(σ:ℂ)+1} z = 0 := by
  have h0 := (hgf_hasFPowerSeries σ).hasSum (y := z) (by simp)
  have h1 := (hgf_deriv_hasFPowerSeries σ).hasSum (y := z) (by simp)
  have h2 := (hgf_deriv2_hasFPowerSeries σ).hasSum (y := z) (by simp)
  simp only [scalarSeries_apply] at h0 h1 h2
  set g : ℕ → ℂ := fun n => if n = 0 then 0 else z^n * (hgfDeriv2Series σ).coeff (n-1) with hg
  have hshift : HasSum (fun n => g (n+1))
      (z * deriv (deriv (Complex.regularizedHGFun 0 {(σ:ℂ)+1})) (0+z)) := by
    have hm := h2.mul_left z
    refine hm.congr_fun ?_
    intro n
    simp only [g, Nat.succ_ne_zero, ite_false]
    rw [Nat.succ_sub_one, pow_succ]
    ring
  have hZ : HasSum g (z * deriv (deriv (Complex.regularizedHGFun 0 {(σ:ℂ)+1})) (0+z)) := by
    have := (hasSum_nat_add_iff (f := g) 1).mp hshift
    simpa [g] using this
  have hB : HasSum (fun n => ((σ:ℂ)+1) * (z^n * (hgfDerivSeries σ).coeff n))
      (((σ:ℂ)+1) * deriv (Complex.regularizedHGFun 0 {(σ:ℂ)+1}) (0+z)) := h1.mul_left _
  have hsum := (hZ.add hB).sub h0
  have hseq : (fun n => g n + ((σ:ℂ)+1) * (z^n * (hgfDerivSeries σ).coeff n)
        - z^n * (hgfSeries σ).coeff n) = fun _ => 0 := by
    funext n
    rcases n with _ | n
    · simpa [g, hgfSeries, hgfDerivSeries_coeff] using HGF_ode_aux_gen_zero σ hσ
    · simpa [g, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one] using HGF_ode_aux_gen_succ σ hσ n z
  rw [hseq] at hsum
  have hzero : HasSum (fun _ : ℕ => (0:ℂ)) 0 := hasSum_zero
  simpa using (hzero.unique hsum).symm

end BesselExpansion
end GKP

open Filter
open scoped Topology BigOperators

namespace GKP
namespace BesselExpansion

lemma IνR_eq_mul_I2 {σ u : ℝ} (hu : 0 < u) :
    IνR σ u = Real.rpow (u/2) σ * I2 σ u := by
  have hpos : 0 < u/2 := by linarith
  have hrp : Real.rpow (u/2) σ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos σ)
  unfold I2 IνR
  field_simp

lemma hasDerivAt_rpow_half {σ : ℝ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => Real.rpow (u/2) σ) ((σ/2) * Real.rpow (u/2) (σ-1)) u := by
  have hpos : 0 < u/2 := by linarith
  have houter : HasDerivAt (fun v : ℝ => Real.rpow v σ)
      (σ * Real.rpow (u/2) (σ-1)) (u/2) :=
    Real.hasDerivAt_rpow_const (x := u/2) (p := σ) (Or.inl (ne_of_gt hpos))
  have hinner : HasDerivAt (fun u : ℝ => u/2) (1/2) u := (hasDerivAt_id u).div_const 2
  have h := houter.comp u hinner
  have hval : σ * Real.rpow (u/2) (σ-1) * (1/2) = (σ/2) * Real.rpow (u/2) (σ-1) := by
    ring
  rw [hval] at h
  exact h

theorem hasDerivAt_IνR {σ : ℝ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => IνR σ v)
      (((σ/2) * Real.rpow (u/2) (σ-1)) * I2 σ u
        + Real.rpow (u/2) σ * deriv (fun v : ℝ => I2 σ v) u) u := by
  have hw := hasDerivAt_rpow_half (σ := σ) hu
  have hI2 : HasDerivAt (fun v : ℝ => I2 σ v) (deriv (fun v : ℝ => I2 σ v) u) u :=
    (hasDerivAt_I2 (μ := σ) hu).differentiableAt.hasDerivAt
  have hmul := hw.mul hI2
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
  exact IνR_eq_mul_I2 hv

theorem hasDerivAt_KνR {ν : ℝ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => KνR ν v)
      (((Real.pi/2) / Real.sin (Real.pi*ν))
        * ((((-ν/2) * Real.rpow (u/2) (-ν-1)) * I2 (-ν) u
              + Real.rpow (u/2) (-ν) * deriv (fun v : ℝ => I2 (-ν) v) u)
            - (((ν/2) * Real.rpow (u/2) (ν-1)) * I2 ν u
              + Real.rpow (u/2) ν * deriv (fun v : ℝ => I2 ν v) u))) u := by
  have h1 := hasDerivAt_IνR (σ := -ν) hu
  have h2 := hasDerivAt_IνR (σ := ν) hu
  have hsub := h1.sub h2
  have hmul := hsub.const_mul ((Real.pi/2) / Real.sin (Real.pi*ν))
  simpa [KνR] using hmul

lemma rpow_half_two_mul {ν u : ℝ} (hu : 0 < u) :
    Real.rpow (u/2) (2*ν) = Real.rpow (u/2) ν / Real.rpow (u/2) (-ν) := by
  have hu2 : 0 < u/2 := by linarith
  rw [show 2*ν = ν - (-ν) by ring]
  simpa using Real.rpow_sub hu2 ν (-ν)

lemma KνR_fac {ν u : ℝ} (hu : 0 < u) :
    KνR ν u = ((Real.pi/2) / Real.sin (Real.pi*ν)) * Real.rpow (u/2) (-ν)
      * (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u) := by
  have hu2 : 0 < u/2 := by linarith
  have hw1 : Real.rpow (u/2) (-ν) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu2 (-ν))
  have h1 := IνR_eq_mul_I2 (σ := -ν) hu
  have h2 := IνR_eq_mul_I2 (σ := ν) hu
  have hW := rpow_half_two_mul (ν := ν) hu
  have hI1 : I2 (-ν) u = I1 ν u := rfl
  unfold KνR
  rw [h1, h2, hI1, hW]
  field_simp [hw1]

lemma hasDerivAt_IνR_neg {ν : ℝ} {u : ℝ} (hu : 0 < u) :
    deriv (fun v : ℝ => IνR (-ν) v) u
      = -(ν * Real.rpow (u/2) (-ν) / u) * I1 ν u
        + Real.rpow (u/2) (-ν) * deriv (fun v : ℝ => I1 ν v) u := by
  have hu2 : 0 < u/2 := by linarith
  have h := (hasDerivAt_IνR (σ := -ν) hu).deriv
  have hr : Real.rpow (u/2) (-ν-1) = Real.rpow (u/2) (-ν) / (u/2) := by
    simpa using Real.rpow_sub hu2 (-ν) 1
  rw [hr] at h
  rw [show I2 (-ν) u = I1 ν u from rfl] at h
  rw [show deriv (fun v : ℝ => I2 (-ν) v) u = deriv (fun v : ℝ => I1 ν v) u from rfl] at h
  have h2 : (-ν/2) * (Real.rpow (u/2) (-ν) / (u/2)) * I1 ν u
      + Real.rpow (u/2) (-ν) * deriv (fun v : ℝ => I1 ν v) u
      = -(ν * Real.rpow (u/2) (-ν) / u) * I1 ν u
        + Real.rpow (u/2) (-ν) * deriv (fun v : ℝ => I1 ν v) u := by
    field_simp
  rw [h2] at h
  exact h

lemma hasDerivAt_IνR_pos {ν : ℝ} {u : ℝ} (hu : 0 < u) :
    deriv (fun v : ℝ => IνR ν v) u
      = (ν * Real.rpow (u/2) ν / u) * I2 ν u
        + Real.rpow (u/2) ν * deriv (fun v : ℝ => I2 ν v) u := by
  have hu2 : 0 < u/2 := by linarith
  have h := (hasDerivAt_IνR (σ := ν) hu).deriv
  have hr : Real.rpow (u/2) (ν-1) = Real.rpow (u/2) ν / (u/2) := by
    simpa using Real.rpow_sub hu2 ν 1
  rw [hr] at h
  have h2 : (ν/2) * (Real.rpow (u/2) ν / (u/2)) * I2 ν u
      + Real.rpow (u/2) ν * deriv (fun v : ℝ => I2 ν v) u
      = (ν * Real.rpow (u/2) ν / u) * I2 ν u
        + Real.rpow (u/2) ν * deriv (fun v : ℝ => I2 ν v) u := by
    field_simp
  rw [h2] at h
  exact h

theorem KνR_deriv_ratio {ν : ℝ} {u : ℝ} (hu : 0 < u)
    (hden : I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u ≠ 0)
    (hK0 : KνR ν u ≠ 0) :
    deriv (fun v : ℝ => KνR ν v) u / KνR ν u
      = -ν/u + (deriv (fun v : ℝ => I1 ν v) u
          - Real.rpow (u/2) (2*ν) * deriv (fun v : ℝ => I2 ν v) u
          - (2*ν*Real.rpow (u/2) (2*ν)/u) * I2 ν u)
        / (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u) := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hu2 : 0 < u/2 := by linarith
  have hc : ((Real.pi/2) / Real.sin (Real.pi*ν)) ≠ 0 := by
    intro h
    apply hK0
    rw [KνR_fac hu, h]
    ring
  have hw1 : Real.rpow (u/2) (-ν) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu2 (-ν))
  have hW : Real.rpow (u/2) (2*ν) = Real.rpow (u/2) ν / Real.rpow (u/2) (-ν) :=
    rpow_half_two_mul hu
  have hsin : Real.sin (Real.pi*ν) ≠ 0 := by
    intro h
    exact hc (by rw [h]; simp)
  have hden3 : Real.rpow (u/2) (-ν) * I1 ν u - Real.rpow (u/2) ν * I2 ν u ≠ 0 := by
    have hfac : Real.rpow (u/2) (-ν) * I1 ν u - Real.rpow (u/2) ν * I2 ν u
        = Real.rpow (u/2) (-ν) * (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u) := by
      rw [hW]
      field_simp [hw1]
    rw [hfac]
    exact mul_ne_zero hw1 hden
  
  have hd1 := hasDerivAt_IνR_neg (ν := ν) hu
  have hd2 := hasDerivAt_IνR_pos (ν := ν) hu
  have hderivK : deriv (fun v : ℝ => KνR ν v) u
      = ((Real.pi/2) / Real.sin (Real.pi*ν))
          * (deriv (fun v : ℝ => IνR (-ν) v) u - deriv (fun v : ℝ => IνR ν v) u) := by
    have hfun : (fun v : ℝ => KνR ν v)
        = fun v : ℝ => ((Real.pi/2) / Real.sin (Real.pi*ν)) * (IνR (-ν) v - IνR ν v) := rfl
    rw [hfun, deriv_const_mul_field]
    congr 1
    exact deriv_sub ((hasDerivAt_IνR (σ := -ν) hu).differentiableAt)
      ((hasDerivAt_IνR (σ := ν) hu).differentiableAt)
  rw [hderivK, hd1, hd2]
  rw [KνR_fac hu]
  rw [hW]
  field_simp [hden, hden3, hsin, hw1]
  ring

lemma W_tendsto_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun u : ℝ => Real.rpow (u/2) (2*ν)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h2 : Tendsto (fun u : ℝ => (u/2)^2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    have h1 : Tendsto (fun u : ℝ => (u/2)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun u : ℝ => (u/2)^2) := by fun_prop
      have ht : Tendsto (fun u : ℝ => (u/2)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
        simpa using this
      exact ht
    have h2pos : ∀ᶠ u in 𝓝[>] (0:ℝ), (0:ℝ) < (u/2)^2 := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : (0:ℝ) < u := by simpa using hu
      exact sq_pos_of_pos (by linarith : (0:ℝ) < u/2)
    exact tendsto_nhdsWithin_iff.mpr ⟨h1, h2pos⟩
  have hcomp := (rpow_tendsto_zero hν).comp h2
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : (0:ℝ) < u := by simpa using hu
  have hu2 : 0 < u/2 := by linarith
  have heq : Real.rpow (u/2) (2*ν) = Real.rpow ((u/2)^2) ν := by
    rw [show Real.rpow (u/2) (2*ν) = Real.rpow (Real.rpow (u/2) 2) ν
        from Real.rpow_mul (le_of_lt hu2) 2 ν]
    have h2eq : Real.rpow (u/2) 2 = (u/2)^2 := by
      simpa using Real.rpow_natCast (u/2) 2
    rw [h2eq]
  exact heq.symm

lemma W_le_sq {ν u : ℝ} (hν : 1 ≤ ν) (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.rpow (u/2) (2*ν) ≤ u^2 := by
  have hu2 : 0 < u/2 := by linarith
  have hle1 : u/2 ≤ 1 := by linarith
  have hexp : (2:ℝ) ≤ 2*ν := by linarith
  have h1 : Real.rpow (u/2) (2*ν) ≤ Real.rpow (u/2) 2 :=
    Real.rpow_le_rpow_of_exponent_ge hu2 hle1 hexp
  have h2 : Real.rpow (u/2) 2 = (u/2)^2 := by
    simpa using Real.rpow_natCast (u/2) 2
  rw [h2] at h1
  nlinarith

theorem KνR_eventually_ne_zero {ν : ℝ} (hν : 0 < ν)
    (hsin : Real.sin (Real.pi*ν) ≠ 0) (hΓ : Real.Gamma ν ≠ 0)
    (hΓ1 : Real.Gamma (1-ν) ≠ 0) :
    ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), KνR ν u ≠ 0 := by
  have hlim := KνR_leading hν hsin hΓ hΓ1
  have hne : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), KνR ν u / ((2:ℝ)^(ν-1) * Real.Gamma ν * Real.rpow u (-ν)) ≠ 0 :=
    hlim.eventually_ne (by norm_num)
  filter_upwards [hne] with u hu hK
  exact hu (by rw [hK, zero_div])

theorem den_eventually_ne_zero {ν : ℝ} (hν : 0 < ν)
    (hΓ1 : Real.Gamma (1-ν) ≠ 0) :
    ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u ≠ 0 := by
  have hI1 := I1_tendsto ν
  have hI2 := I2_tendsto ν
  have hW := W_tendsto_zero hν
  have hprod : Tendsto (fun u : ℝ => Real.rpow (u/2) (2*ν) * I2 ν u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hW.mul hI2
  have hlim : Tendsto (fun u : ℝ => I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u)
      (𝓝[>] (0:ℝ)) (𝓝 (1 / Real.Gamma (1-ν))) := by
    simpa using hI1.sub hprod
  exact hlim.eventually_ne (by exact one_div_ne_zero hΓ1)

lemma den_eventually_lower {ν : ℝ} (hν : 0 < ν) (hΓ1 : Real.Gamma (1-ν) ≠ 0) :
    ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      (1 / |Real.Gamma (1-ν)|) / 2 ≤ |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u| := by
  set A : ℝ := 1 / Real.Gamma (1-ν) with hA
  have hAne : A ≠ 0 := by rw [hA]; exact one_div_ne_zero hΓ1
  have hI1 := I1_tendsto ν
  have hI2 := I2_tendsto ν
  have hW := W_tendsto_zero hν
  have hprod : Tendsto (fun u : ℝ => Real.rpow (u/2) (2*ν) * I2 ν u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hW.mul hI2
  have hlim : Tendsto (fun u : ℝ => I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u)
      (𝓝[>] (0:ℝ)) (𝓝 A) := by
    simpa [hA] using hI1.sub hprod
  have hdist : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      dist (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u) A < |A|/2 :=
    Metric.tendsto_nhds.mp hlim (|A|/2) (by positivity)
  filter_upwards [hdist] with u hd
  rw [Real.dist_eq] at hd
  have h1 : |A| ≤ |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u|
      + |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u - A| := by
    calc |A| = |(A - (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u))
          + (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u)| := by ring_nf
      _ ≤ |A - (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u)|
            + |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u| := abs_add_le _ _
      _ = |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u - A|
            + |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u| := by rw [abs_sub_comm]
      _ = |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u|
            + |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u - A| := by ring
  have hApos : 0 < |A| := abs_pos.mpr hAne
  have : |A| - |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u - A|
      ≤ |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u| := by linarith
  have hhalf : |A|/2 < |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u| := by
    have hlt : |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u - A| < |A|/2 := by
      simpa [abs_sub_comm] using hd
    linarith
  have hA_eq : (1 / |Real.Gamma (1-ν)|) / 2 = |A|/2 := by
    rw [hA, abs_div]
    norm_num
  rw [hA_eq]
  exact le_of_lt hhalf

lemma eventually_u_lt_one : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), u < 1 :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ) < 1))

lemma I2_abs_eventually_bounded (ν : ℝ) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), |I2 ν u| ≤ C := by
  obtain ⟨C2, hC2⟩ := I2_expansion ν
  refine ⟨|1 / Real.Gamma (ν+1)| + |C2|, ?_⟩
  filter_upwards [hC2, eventually_u_lt_one, self_mem_nhdsWithin] with u h2 hu1 hu0
  have hu' : (0:ℝ) < u := by simpa using hu0
  have hstep : |I2 ν u - 1 / Real.Gamma (ν+1)| ≤ |C2| * u^2 :=
    le_trans h2 (mul_le_mul_of_nonneg_right (le_abs_self C2) (sq_nonneg u))
  have hu2le1 : u^2 ≤ 1 := by nlinarith
  have hC2u : |C2| * u^2 ≤ |C2| := by
    calc |C2| * u^2 ≤ |C2| * 1 := mul_le_mul_of_nonneg_left hu2le1 (abs_nonneg _)
      _ = |C2| := mul_one _
  calc |I2 ν u| = |(I2 ν u - 1 / Real.Gamma (ν+1)) + 1 / Real.Gamma (ν+1)| := by ring_nf
    _ ≤ |I2 ν u - 1 / Real.Gamma (ν+1)| + |1 / Real.Gamma (ν+1)| := abs_add_le _ _
    _ ≤ |C2| + |1 / Real.Gamma (ν+1)| := by linarith
    _ = |1 / Real.Gamma (ν+1)| + |C2| := by ring

lemma I1_abs_eventually_bounded (ν : ℝ) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), |I1 ν u| ≤ C := by
  obtain ⟨C1, hC1⟩ := I1_expansion ν
  refine ⟨|1 / Real.Gamma (1-ν)| + |C1|, ?_⟩
  filter_upwards [hC1, eventually_u_lt_one, self_mem_nhdsWithin] with u h1 hu1 hu0
  have hu' : (0:ℝ) < u := by simpa using hu0
  have hstep : |I1 ν u - 1 / Real.Gamma (1-ν)| ≤ |C1| * u^2 :=
    le_trans h1 (mul_le_mul_of_nonneg_right (le_abs_self C1) (sq_nonneg u))
  have hu2le1 : u^2 ≤ 1 := by nlinarith
  have hC1u : |C1| * u^2 ≤ |C1| := by
    calc |C1| * u^2 ≤ |C1| * 1 := mul_le_mul_of_nonneg_left hu2le1 (abs_nonneg _)
      _ = |C1| := mul_one _
  calc |I1 ν u| = |(I1 ν u - 1 / Real.Gamma (1-ν)) + 1 / Real.Gamma (1-ν)| := by ring_nf
    _ ≤ |I1 ν u - 1 / Real.Gamma (1-ν)| + |1 / Real.Gamma (1-ν)| := abs_add_le _ _
    _ ≤ |C1| + |1 / Real.Gamma (1-ν)| := by linarith
    _ = |1 / Real.Gamma (1-ν)| + |C1| := by ring

theorem I1'_sub_W_I2'_bigO (hν : 1 ≤ ν) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      |deriv (fun v : ℝ => I1 ν v) u
        - Real.rpow (u/2) (2*ν) * deriv (fun v : ℝ => I2 ν v) u| ≤ C * u := by
  obtain ⟨C1, hC1⟩ := I1_deriv_bound ν
  obtain ⟨C2, hC2⟩ := I2_deriv_bound ν
  refine ⟨|C1| + |C2|, ?_⟩
  filter_upwards [hC1, hC2, eventually_u_lt_one, self_mem_nhdsWithin] with u h1 h2 hu1 hu0
  have hu' : (0:ℝ) < u := by simpa using hu0
  have hu2le1 : u^2 ≤ 1 := by nlinarith
  have hWle : Real.rpow (u/2) (2*ν) ≤ u^2 := W_le_sq hν hu' (le_of_lt hu1)
  have hWnonneg : 0 ≤ Real.rpow (u/2) (2*ν) :=
    le_of_lt (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < u/2) (2*ν))
  have h1' : |deriv (fun v : ℝ => I1 ν v) u| ≤ |C1| * u :=
    le_trans h1 (mul_le_mul_of_nonneg_right (le_abs_self C1) (le_of_lt hu'))
  have h2' : |deriv (fun v : ℝ => I2 ν v) u| ≤ |C2| * u :=
    le_trans h2 (mul_le_mul_of_nonneg_right (le_abs_self C2) (le_of_lt hu'))
  have hWterm : Real.rpow (u/2) (2*ν) * |deriv (fun v : ℝ => I2 ν v) u| ≤ |C2| * u := by
    calc Real.rpow (u/2) (2*ν) * |deriv (fun v : ℝ => I2 ν v) u|
        ≤ u^2 * (|C2| * u) := mul_le_mul hWle h2' (abs_nonneg _) (by positivity)
      _ ≤ |C2| * u := by
          have hcube : u^2 * (|C2| * u) = |C2| * u^3 := by ring
          rw [hcube]
          have hu3 : u^3 ≤ u := by
            calc u^3 = u * u^2 := by ring
              _ ≤ u * 1 := mul_le_mul_of_nonneg_left hu2le1 (le_of_lt hu')
              _ = u := by ring
          exact mul_le_mul_of_nonneg_left hu3 (abs_nonneg _)
  have hsplit : |deriv (fun v : ℝ => I1 ν v) u
      - Real.rpow (u/2) (2*ν) * deriv (fun v : ℝ => I2 ν v) u|
      ≤ |deriv (fun v : ℝ => I1 ν v) u|
        + |Real.rpow (u/2) (2*ν) * deriv (fun v : ℝ => I2 ν v) u| := abs_sub _ _
  have hmul : |Real.rpow (u/2) (2*ν) * deriv (fun v : ℝ => I2 ν v) u|
      = Real.rpow (u/2) (2*ν) * |deriv (fun v : ℝ => I2 ν v) u| := by
    rw [abs_mul, abs_of_nonneg hWnonneg]
  rw [hmul] at hsplit
  calc |deriv (fun v : ℝ => I1 ν v) u
        - Real.rpow (u/2) (2*ν) * deriv (fun v : ℝ => I2 ν v) u|
      ≤ |deriv (fun v : ℝ => I1 ν v) u| + Real.rpow (u/2) (2*ν) * |deriv (fun v : ℝ => I2 ν v) u| := hsplit
    _ ≤ |C1| * u + |C2| * u := by linarith
    _ = (|C1| + |C2|) * u := by ring

theorem W_div_I2_bigO (hν : 1 ≤ ν) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      |(2*ν*Real.rpow (u/2) (2*ν)/u) * I2 ν u| ≤ C * u := by
  obtain ⟨C2, hC2⟩ := I2_abs_eventually_bounded ν
  refine ⟨2*ν*|C2|, ?_⟩
  filter_upwards [hC2, eventually_u_lt_one, self_mem_nhdsWithin] with u h2 hu1 hu0
  have hu' : (0:ℝ) < u := by simpa using hu0
  have hWle : Real.rpow (u/2) (2*ν) ≤ u^2 := W_le_sq hν hu' (le_of_lt hu1)
  have hWnonneg : 0 ≤ Real.rpow (u/2) (2*ν) :=
    le_of_lt (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < u/2) (2*ν))
  have hWdiv : Real.rpow (u/2) (2*ν) / u ≤ u := by
    have h0 : Real.rpow (u/2) (2*ν) / u ≤ u^2 / u := div_le_div_of_nonneg_right hWle (le_of_lt hu')
    have h1 : u^2 / u = u := by field_simp
    linarith
  have hI2le : |I2 ν u| ≤ |C2| := le_trans h2 (le_abs_self C2)
  have hcoef : |2*ν*Real.rpow (u/2) (2*ν)/u| = 2*ν*(Real.rpow (u/2) (2*ν)/u) := by
    rw [show 2*ν*Real.rpow (u/2) (2*ν)/u = (2*ν) * (Real.rpow (u/2) (2*ν)/u) by ring,
      abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*ν),
      abs_of_nonneg (div_nonneg hWnonneg (le_of_lt hu'))]
  rw [abs_mul, hcoef]
  calc 2*ν*(Real.rpow (u/2) (2*ν)/u) * |I2 ν u|
      ≤ 2*ν*u * |C2| := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hWdiv (by positivity : (0:ℝ) ≤ 2*ν)) hI2le (abs_nonneg _) (by positivity)
    _ = 2*ν*|C2| * u := by ring

theorem mu_pow_den_bigO (hν : 1 ≤ ν) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      |(2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)))
          * Real.rpow u (2*ν-1)
          * (I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u)| ≤ C * u := by
  obtain ⟨C1, hC1⟩ := I1_abs_eventually_bounded ν
  obtain ⟨C2, hC2⟩ := I2_abs_eventually_bounded ν
  set mu : ℝ := 2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)) with hmu
  refine ⟨|mu| * (|C1| + |C2|), ?_⟩
  filter_upwards [hC1, hC2, eventually_u_lt_one, self_mem_nhdsWithin] with u h1 h2 hu1 hu0
  have hu' : (0:ℝ) < u := by simpa using hu0
  have hWle : Real.rpow (u/2) (2*ν) ≤ u^2 := W_le_sq hν hu' (le_of_lt hu1)
  have hWnonneg : 0 ≤ Real.rpow (u/2) (2*ν) :=
    le_of_lt (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < u/2) (2*ν))
  have hWle1 : Real.rpow (u/2) (2*ν) ≤ 1 := by nlinarith
  have hden : |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u| ≤ |C1| + |C2| := by
    have hs : |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u|
        ≤ |I1 ν u| + |Real.rpow (u/2) (2*ν) * I2 ν u| := abs_sub _ _
    have hm : |Real.rpow (u/2) (2*ν) * I2 ν u| ≤ |C2| := by
      rw [abs_mul, abs_of_nonneg hWnonneg]
      calc Real.rpow (u/2) (2*ν) * |I2 ν u| ≤ 1 * |C2| :=
            mul_le_mul hWle1 (le_trans h2 (le_abs_self C2)) (abs_nonneg _) (by norm_num)
        _ = |C2| := one_mul _
    have hb1 : |I1 ν u| ≤ |C1| := le_trans h1 (le_abs_self C1)
    linarith
  have hpow_le : Real.rpow u (2*ν-1) ≤ u := by
    have hexp : (1:ℝ) ≤ 2*ν-1 := by linarith
    calc Real.rpow u (2*ν-1) ≤ Real.rpow u 1 :=
          Real.rpow_le_rpow_of_exponent_ge hu' (le_of_lt hu1) hexp
      _ = u := by simpa using Real.rpow_one u
  have hpow_nonneg : 0 ≤ Real.rpow u (2*ν-1) := le_of_lt (Real.rpow_pos_of_pos hu' (2*ν-1))
  rw [abs_mul, abs_mul]
  calc |mu| * |Real.rpow u (2*ν-1)| * |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u|
      = |mu| * Real.rpow u (2*ν-1) * |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u| := by
        rw [abs_of_nonneg hpow_nonneg]
    _ ≤ |mu| * u * (|C1| + |C2|) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
        · exact hden
        · exact abs_nonneg _
        · positivity
    _ = |mu| * (|C1| + |C2|) * u := by ring

theorem KνR_log_deriv_expansion {ν : ℝ} (hν : 1 ≤ ν)
    (hsin : Real.sin (Real.pi*ν) ≠ 0) (hΓ : Real.Gamma ν ≠ 0)
    (hΓ1 : Real.Gamma (1-ν) ≠ 0) (hΓp : Real.Gamma (ν+1) ≠ 0) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ),
      |deriv (fun v : ℝ => KνR ν v) u / KνR ν u
        + ν/u
        + (2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)))
            * Real.rpow u (2*ν-1)| ≤ C * u := by
  have hν0 : 0 < ν := by linarith
  set mu : ℝ := 2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)) with hmu
  set A : ℝ := 1 / Real.Gamma (1-ν) with hA
  have hAne : A ≠ 0 := by rw [hA]; exact one_div_ne_zero hΓ1
  have hApos : 0 < |A| := abs_pos.mpr hAne
  obtain ⟨CA, hCA⟩ := I1'_sub_W_I2'_bigO hν
  obtain ⟨CB, hCB⟩ := W_div_I2_bigO hν
  obtain ⟨CC, hCC⟩ := mu_pow_den_bigO hν
  have hKne := KνR_eventually_ne_zero hν0 hsin hΓ hΓ1
  have hdene := den_eventually_ne_zero hν0 hΓ1
  have hdenlow := den_eventually_lower hν0 hΓ1
  refine ⟨2 * (|CA| + |CB| + |CC|) / |A|, ?_⟩
  filter_upwards [hCA, hCB, hCC, hKne, hdene, hdenlow, self_mem_nhdsWithin]
    with u hA' hB' hC' hKne' hdene' hdenlow' hu0
  have hu' : (0:ℝ) < u := by simpa using hu0
  have hdenpos : 0 < |I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u| :=
    lt_of_lt_of_le (by positivity) hdenlow'
  set W : ℝ := Real.rpow (u/2) (2*ν) with hWdef
  set den : ℝ := I1 ν u - W * I2 ν u with hden_def
  set I1' : ℝ := deriv (fun v : ℝ => I1 ν v) u with hI1'
  set I2' : ℝ := deriv (fun v : ℝ => I2 ν v) u with hI2'
  
  rw [KνR_deriv_ratio hu' hdene' hKne']
  
  have hcomb : -ν/u + (I1' - W * I2' - (2*ν*W/u) * I2 ν u) / den + ν/u
        + mu * Real.rpow u (2*ν-1)
      = ((I1' - W * I2' - (2*ν*W/u) * I2 ν u) + mu * Real.rpow u (2*ν-1) * den) / den := by
    field_simp [ne_of_gt hdenpos]
    ring
  rw [hcomb, abs_div]
  
  have hA'' : |I1' - W * I2'| ≤ |CA| * u := by
    have hthis := hA'
    rw [hI1', hI2', hWdef] at hthis
    rw [show W = Real.rpow (u/2) (2*ν) from hWdef]
    exact le_trans hthis (mul_le_mul_of_nonneg_right (le_abs_self CA) (le_of_lt hu'))
  have hB'' : |(2*ν*W/u) * I2 ν u| ≤ |CB| * u := by
    have hthis := hB'
    rw [hWdef] at hthis
    rw [show W = Real.rpow (u/2) (2*ν) from hWdef]
    exact le_trans hthis (mul_le_mul_of_nonneg_right (le_abs_self CB) (le_of_lt hu'))
  have hC'' : |mu * Real.rpow u (2*ν-1) * den| ≤ |CC| * u := by
    have hden : den = I1 ν u - Real.rpow (u/2) (2*ν) * I2 ν u := by
      rw [hden_def, hWdef]
    rw [hden]
    rw [show mu = 2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)) from hmu]
    exact le_trans hC' (mul_le_mul_of_nonneg_right (le_abs_self CC) (le_of_lt hu'))
  have hN : |(I1' - W * I2' - (2*ν*W/u) * I2 ν u) + mu * Real.rpow u (2*ν-1) * den|
      ≤ (|CA| + |CB| + |CC|) * u := by
    have h1 : |(I1' - W * I2') - ((2*ν*W/u) * I2 ν u)|
        ≤ |I1' - W * I2'| + |(2*ν*W/u) * I2 ν u| := abs_sub _ _
    have h2 : |(I1' - W * I2' - (2*ν*W/u) * I2 ν u) + mu * Real.rpow u (2*ν-1) * den|
        ≤ |(I1' - W * I2') - ((2*ν*W/u) * I2 ν u)| + |mu * Real.rpow u (2*ν-1) * den| :=
      abs_add_le _ _
    have h3 : |I1' - W * I2'| + |(2*ν*W/u) * I2 ν u| ≤ |CA| * u + |CB| * u := by linarith
    have h4 : |(I1' - W * I2') - ((2*ν*W/u) * I2 ν u)|
        ≤ |CA| * u + |CB| * u := le_trans h1 h3
    have h5 : |(I1' - W * I2' - (2*ν*W/u) * I2 ν u) + mu * Real.rpow u (2*ν-1) * den|
        ≤ |CA| * u + |CB| * u + |CC| * u := by linarith
    calc |(I1' - W * I2' - (2*ν*W/u) * I2 ν u) + mu * Real.rpow u (2*ν-1) * den|
        ≤ |CA| * u + |CB| * u + |CC| * u := h5
      _ = (|CA| + |CB| + |CC|) * u := by ring
  
  have hdenA : |A| / 2 ≤ |den| := by
    rw [hA, hden_def, hWdef]
    rw [show |1 / Real.Gamma (1-ν)| = 1 / |Real.Gamma (1-ν)| by rw [abs_div]; norm_num]
    exact hdenlow'
  
  have hdiv : |(I1' - W * I2' - (2*ν*W/u) * I2 ν u) + mu * Real.rpow u (2*ν-1) * den| / |den|
      ≤ ((|CA| + |CB| + |CC|) * u) / (|A|/2) := by
    have hCu : 0 ≤ (|CA| + |CB| + |CC|) * u := by
      have h0 : 0 ≤ (|CA| + |CB| + |CC|) := by positivity
      exact mul_nonneg h0 (le_of_lt hu')
    have hstep1 : |(I1' - W * I2' - (2*ν*W/u) * I2 ν u) + mu * Real.rpow u (2*ν-1) * den| / |den|
        ≤ ((|CA| + |CB| + |CC|) * u) / |den| :=
      div_le_div_of_nonneg_right hN (abs_nonneg _)
    have hstep2 : ((|CA| + |CB| + |CC|) * u) / |den|
        ≤ ((|CA| + |CB| + |CC|) * u) / (|A|/2) :=
      div_le_div_of_nonneg_left hCu (by positivity : (0:ℝ) < |A|/2) hdenA
    linarith
  calc |(I1' - W * I2' - (2*ν*W/u) * I2 ν u) + mu * Real.rpow u (2*ν-1) * den| / |den|
      ≤ ((|CA| + |CB| + |CC|) * u) / (|A|/2) := hdiv
    _ = 2 * (|CA| + |CB| + |CC|) / |A| * u := by
        field_simp [ne_of_gt hApos]

theorem flux_KνR_expansion {ν : ℝ} (hν : 1 ≤ ν)
    (hsin : Real.sin (Real.pi*ν) ≠ 0) (hΓ : Real.Gamma ν ≠ 0)
    (hΓ1 : Real.Gamma (1-ν) ≠ 0) (hΓp : Real.Gamma (ν+1) ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, ∀ᶠ k : ℝ in 𝓝[>] (0:ℝ),
      |Correlator.fluxAt (fun z : ℝ => z^2 * KνR ν (k*z) / (R^2 * KνR ν (k*R))) R
        - ((2-ν)/R^4
          - (2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)))
              * (k/R^3) * Real.rpow (k*R) (2*ν-1))| ≤ C * k^2 := by
  have hν0 : 0 < ν := by linarith
  set mu : ℝ := 2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)) with hmu
  obtain ⟨C0, hC0⟩ := KνR_log_deriv_expansion hν hsin hΓ hΓ1 hΓp
  
  have hcomp : Tendsto (fun k : ℝ => k*R) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    have hcont : Tendsto (fun k : ℝ => k*R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have h : Tendsto (fun k : ℝ => k*R) (𝓝 (0:ℝ)) (𝓝 (0*R)) :=
        (continuous_id.mul continuous_const).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨hcont, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk' : (0:ℝ) < k := by simpa using hk
    exact mul_pos hk' hR
  have hC0' : ∀ᶠ k : ℝ in 𝓝[>] (0:ℝ),
      |deriv (fun v : ℝ => KνR ν v) (k*R) / KνR ν (k*R)
        + ν/(k*R) + mu * Real.rpow (k*R) (2*ν-1)| ≤ C0 * (k*R) := by
    have := hcomp.eventually hC0
    simpa [hmu] using this
  have hKne' : ∀ᶠ k : ℝ in 𝓝[>] (0:ℝ), KνR ν (k*R) ≠ 0 :=
    hcomp.eventually (KνR_eventually_ne_zero hν0 hsin hΓ hΓ1)
  have hkRpos : ∀ᶠ k : ℝ in 𝓝[>] (0:ℝ), 0 < k*R := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk' : (0:ℝ) < k := by simpa using hk
    exact mul_pos hk' hR
  refine ⟨C0 / R^2, ?_⟩
  filter_upwards [hC0', hKne', hkRpos, self_mem_nhdsWithin] with k hb hK0 hkR hk0
  have hk' : (0:ℝ) < k := by simpa using hk0
  have hRne : R ≠ 0 := ne_of_gt hR
  have hkne : k ≠ 0 := ne_of_gt hk'
  have hdiff : DifferentiableAt ℝ (KνR ν) (k*R) :=
    (hasDerivAt_KνR hkR).differentiableAt
  rw [FluxDerivation.flux_formula (KνR ν) k R hRne hdiff hK0]
  set e : ℝ := deriv (fun v : ℝ => KνR ν v) (k*R) / KνR ν (k*R)
    + ν/(k*R) + mu * Real.rpow (k*R) (2*ν-1) with he
  have heq : 2/R^4 + (k/R^3) * (deriv (fun v : ℝ => KνR ν v) (k*R) / KνR ν (k*R))
      - ((2-ν)/R^4 - mu * (k/R^3) * Real.rpow (k*R) (2*ν-1))
      = (k/R^3) * e := by
    rw [he]
    field_simp [hRne, hkne]
    ring
  rw [heq]
  rw [abs_mul]
  have hkR3pos : 0 < k/R^3 := by positivity
  rw [abs_of_pos hkR3pos]
  have hbound : |e| ≤ C0 * (k*R) := by
    simpa [he] using hb
  calc (k/R^3) * |e| ≤ (k/R^3) * (C0 * (k*R)) := by
        apply mul_le_mul_of_nonneg_left hbound (le_of_lt hkR3pos)
    _ = C0 / R^2 * k^2 := by
        field_simp [hRne]

lemma flux_nonanalytic_term {ν k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    (2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1))) * (k/R^3) * Real.rpow (k*R) (2*ν-1)
      = (2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)))
          * Real.rpow k (2*ν) * Real.rpow R (2*ν-4) := by
  have hmul : Real.rpow (k*R) (2*ν-1) = Real.rpow k (2*ν-1) * Real.rpow R (2*ν-1) :=
    Real.mul_rpow (le_of_lt hk) (le_of_lt hR)
  have hk1 : k * Real.rpow k (2*ν-1) = Real.rpow k (2*ν) := by
    rw [show Real.rpow k (2*ν) = Real.rpow k (1 + (2*ν-1)) from by congr 1; ring]
    rw [show Real.rpow k (1 + (2*ν-1)) = Real.rpow k 1 * Real.rpow k (2*ν-1)
        from Real.rpow_add hk 1 (2*ν-1)]
    rw [show Real.rpow k 1 = k from by simpa using Real.rpow_one k]
  have hR1 : Real.rpow R (2*ν-1) / R^3 = Real.rpow R (2*ν-4) := by
    rw [show Real.rpow R (2*ν-4) = Real.rpow R ((2*ν-1) - 3) from by congr 1; ring]
    rw [show Real.rpow R ((2*ν-1)-3) = Real.rpow R (2*ν-1) / Real.rpow R 3 from
      Real.rpow_sub hR (2*ν-1) 3]
    rw [show Real.rpow R 3 = R^3 from by simpa using Real.rpow_natCast R 3]
  calc (2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1))) * (k/R^3) * Real.rpow (k*R) (2*ν-1)
      = (2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)))
          * ((k * Real.rpow k (2*ν-1)) * (Real.rpow R (2*ν-1) / R^3)) := by
        rw [hmul]
        field_simp
    _ = (2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)))
          * (Real.rpow k (2*ν) * Real.rpow R (2*ν-4)) := by
        rw [hk1, hR1]
    _ = (2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)))
          * Real.rpow k (2*ν) * Real.rpow R (2*ν-4) := by ring

theorem twoPoint_KνR_expansion {ν : ℝ} (hν : 1 ≤ ν)
    (hsin : Real.sin (Real.pi*ν) ≠ 0) (hΓ : Real.Gamma ν ≠ 0)
    (hΓ1 : Real.Gamma (1-ν) ≠ 0) (hΓp : Real.Gamma (ν+1) ≠ 0)
    {R : ℝ} (hR : 0 < R) (N : ℝ) :
    ∃ C : ℝ, ∀ᶠ k : ℝ in 𝓝[>] (0:ℝ),
      |(N^2/(16*Real.pi^2))
          * Correlator.fluxAt (fun z : ℝ => z^2 * KνR ν (k*z) / (R^2 * KνR ν (k*R))) R
        - (N^2/(16*Real.pi^2))
          * ((2-ν)/R^4
            - (2*ν*(1/2:ℝ)^(2*ν)*(Real.Gamma (1-ν)/Real.Gamma (ν+1)))
                * Real.rpow k (2*ν) * Real.rpow R (2*ν-4))| ≤ C * k^2 := by
  obtain ⟨C0, hC0⟩ := flux_KνR_expansion hν hsin hΓ hΓ1 hΓp (R := R) hR
  refine ⟨|N^2/(16*Real.pi^2)| * C0, ?_⟩
  filter_upwards [hC0, self_mem_nhdsWithin] with k hb hk0
  have hk' : (0:ℝ) < k := by simpa using hk0
  
  have hterm := flux_nonanalytic_term (ν := ν) hk' hR
  rw [hterm] at hb
  rw [← mul_sub, abs_mul]
  rw [show (|N^2/(16*Real.pi^2)| * C0) * k^2
      = |N^2/(16*Real.pi^2)| * (C0 * k^2) by ring]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

end BesselExpansion
end GKP

open Complex
open scoped Topology

namespace GKP.BesselExpansion

noncomputable def FRe (σ : ℝ) (u : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(σ:ℂ)+1} (((u^2/4 : ℝ)) : ℂ)).re

noncomputable def GRe (σ : ℝ) (u : ℝ) : ℝ :=
  (deriv (Complex.regularizedHGFun 0 {(σ:ℂ)+1}) (((u^2/4 : ℝ)) : ℂ)).re

noncomputable def HRe (σ : ℝ) (u : ℝ) : ℝ :=
  (deriv (deriv (Complex.regularizedHGFun 0 {(σ:ℂ)+1})) (((u^2/4 : ℝ)) : ℂ)).re

lemma hasDerivAt_arg' {u : ℝ} : HasDerivAt (fun v : ℝ => v^2/4) (u/2) u := by
  have h1 : HasDerivAt (fun v : ℝ => v^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
  have h2 : HasDerivAt (fun v : ℝ => v^2/4) ((2*u)/4) u := h1.div_const 4
  simpa [show (2*u)/4 = u/2 by ring] using h2

theorem hasDerivAt_FRe (σ : ℝ) (u : ℝ) :
    HasDerivAt (FRe σ) (GRe σ u * (u/2)) u := by
  set b : ℂ := (σ:ℂ) + 1 with hb
  set xfun : ℝ → ℝ := fun v => v^2/4 with hxfun
  have hx : HasDerivAt xfun (u/2) u := hasDerivAt_arg'
  have hcast : HasDerivAt (fun v : ℝ => (xfun v : ℂ)) ((u/2 : ℝ) : ℂ) u := by
    have := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hx
    exact this
  have hF : DifferentiableAt ℂ (HGF b) (xfun u : ℂ) :=
    (Complex.analyticAt_regularizedHGFun_zero (b := {b}) _).differentiableAt
  have hcomp : HasDerivAt (fun v : ℝ => HGF b (xfun v : ℂ))
      (deriv (HGF b) (xfun u : ℂ) * ((u/2 : ℝ) : ℂ)) u :=
    hF.hasDerivAt.comp u hcast
  have hre : HasDerivAt (fun v : ℝ => (HGF b (xfun v : ℂ)).re)
      ((deriv (HGF b) (xfun u : ℂ)).re * (u/2)) u := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
    have hval : Complex.reCLM (deriv (HGF b) (xfun u : ℂ) * ((u/2 : ℝ) : ℂ))
        = (deriv (HGF b) (xfun u : ℂ)).re * (u/2) := by simp [Complex.mul_re]
    rw [hval] at this
    exact this
  change HasDerivAt (fun v : ℝ => (HGF b (xfun v : ℂ)).re)
      ((deriv (HGF b) (xfun u : ℂ)).re * (u/2)) u
  simpa [GRe, xfun, hb] using hre

theorem hasDerivAt_GRe (σ : ℝ) (u : ℝ) :
    HasDerivAt (GRe σ) (HRe σ u * (u/2)) u := by
  set b : ℂ := (σ:ℂ) + 1 with hb
  set xfun : ℝ → ℝ := fun v => v^2/4 with hxfun
  have hx : HasDerivAt xfun (u/2) u := hasDerivAt_arg'
  have hcast : HasDerivAt (fun v : ℝ => (xfun v : ℂ)) ((u/2 : ℝ) : ℂ) u := by
    have := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u hx
    exact this
  have hd : DifferentiableAt ℂ (deriv (HGF b)) (xfun u : ℂ) :=
    (HGF_deriv_analytic b (xfun u : ℂ)).differentiableAt
  have hcomp : HasDerivAt (fun v : ℝ => deriv (HGF b) (xfun v : ℂ))
      (deriv (deriv (HGF b)) (xfun u : ℂ) * ((u/2 : ℝ) : ℂ)) u := by
    have h0 := hd.hasDerivAt.comp u hcast
    simpa [Function.comp_def] using h0
  have hre : HasDerivAt (fun v : ℝ => (deriv (HGF b) (xfun v : ℂ)).re)
      ((deriv (deriv (HGF b)) (xfun u : ℂ)).re * (u/2)) u := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
    have hval : Complex.reCLM (deriv (deriv (HGF b)) (xfun u : ℂ) * ((u/2 : ℝ) : ℂ))
        = (deriv (deriv (HGF b)) (xfun u : ℂ)).re * (u/2) := by simp [Complex.mul_re]
    rw [hval] at this
    exact this
  change HasDerivAt (fun v : ℝ => (deriv (HGF b) (xfun v : ℂ)).re)
      ((deriv (deriv (HGF b)) (xfun u : ℂ)).re * (u/2)) u
  simpa [GRe, HRe, xfun, hb] using hre

theorem hasDerivAt_IνR' {σ u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => IνR σ v)
      (((σ/2) * Real.rpow (u/2) (σ-1)) * FRe σ u
        + Real.rpow (u/2) σ * (GRe σ u * (u/2))) u := by
  have hav := hasDerivAt_rpow_half (σ := σ) hu
  have hF := hasDerivAt_FRe σ u
  have hprod := hav.mul hF
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
  rfl

theorem hasDerivAt_IνR'' {σ u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ =>
        ((σ/2) * Real.rpow (v/2) (σ-1)) * FRe σ v
          + Real.rpow (v/2) σ * (GRe σ v * (v/2)))
      (((σ/2) * ((σ-1)/2) * Real.rpow (u/2) ((σ-1)-1)) * FRe σ u
        + ((σ/2) * Real.rpow (u/2) (σ-1)) * (GRe σ u * (u/2))
        + (((σ/2) * Real.rpow (u/2) (σ-1)) * (GRe σ u * (u/2))
            + Real.rpow (u/2) σ
              * ((HRe σ u * (u/2)) * (u/2) + GRe σ u * (1/2)))) u := by
  have ha := hasDerivAt_rpow_half (σ := σ) hu
  have ha' := (hasDerivAt_rpow_half (σ := σ-1) hu).const_mul (σ/2)
  have hF := hasDerivAt_FRe σ u
  have hG := hasDerivAt_GRe σ u
  have hlin : HasDerivAt (fun v : ℝ => v/2) (1/2) u := (hasDerivAt_id u).div_const 2
  have hG2 : HasDerivAt (fun v : ℝ => GRe σ v * (v/2))
      (HRe σ u * (u/2) * (u/2) + GRe σ u * (1/2)) u := by
    have h0 := hG.mul hlin
    change HasDerivAt (fun v : ℝ => GRe σ v * (v/2))
      (HRe σ u * (u/2) * (u/2) + GRe σ u * (1/2)) u at h0
    exact h0
  have h1 := ha'.mul hF
  have h2 := ha.mul hG2
  have h0 := h1.add h2
  convert h0 using 2
  · ring

theorem besselRes_IνR {σ : ℝ}
    (hσ : ∀ k m : ℕ, σ ≠ -(1 + (k:ℝ) + m)) {u : ℝ} (hu : 0 < u) :
    Bessel.besselRes σ (fun v : ℝ => IνR σ v) u = 0 := by
  have hu2 : 0 < u/2 := by linarith
  have hI1 : deriv (fun v : ℝ => IνR σ v) u
      = ((σ/2) * Real.rpow (u/2) (σ-1)) * FRe σ u
        + Real.rpow (u/2) σ * (GRe σ u * (u/2)) :=
    (hasDerivAt_IνR' (σ := σ) hu).deriv
  have hfunEq : deriv (fun v : ℝ => IνR σ v) =ᶠ[𝓝 u]
      (fun v : ℝ => ((σ/2) * Real.rpow (v/2) (σ-1)) * FRe σ v
        + Real.rpow (v/2) σ * (GRe σ v * (v/2))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact (hasDerivAt_IνR' (σ := σ) hv).deriv
  have hI2 : deriv (deriv (fun v : ℝ => IνR σ v)) u
      = ((σ/2) * ((σ-1)/2) * Real.rpow (u/2) ((σ-1)-1)) * FRe σ u
        + ((σ/2) * Real.rpow (u/2) (σ-1)) * (GRe σ u * (u/2))
        + (((σ/2) * Real.rpow (u/2) (σ-1)) * (GRe σ u * (u/2))
            + Real.rpow (u/2) σ
              * ((HRe σ u * (u/2)) * (u/2) + GRe σ u * (1/2))) := by
    rw [hfunEq.deriv_eq]
    exact (hasDerivAt_IνR'' (σ := σ) hu).deriv
  have ha1 : ((σ/2) * Real.rpow (u/2) (σ-1))
      = σ * Real.rpow (u/2) σ / u := by
    have h : Real.rpow (u/2) (σ-1) = Real.rpow (u/2) σ / (u/2) := by
      simpa using Real.rpow_sub hu2 σ 1
    rw [h]
    field_simp
  have ha2 : ((σ/2) * ((σ-1)/2) * Real.rpow (u/2) ((σ-1)-1))
      = σ * (σ-1) * Real.rpow (u/2) σ / u^2 := by
    have h1 : Real.rpow (u/2) ((σ-1)-1) = Real.rpow (u/2) (σ-1) / (u/2) := by
      simpa using Real.rpow_sub hu2 (σ-1) 1
    have h2 : Real.rpow (u/2) (σ-1) = Real.rpow (u/2) σ / (u/2) := by
      simpa using Real.rpow_sub hu2 σ 1
    rw [h1, h2]
    field_simp
  have hode := HGF_ode_gen (σ := σ) hσ (((u^2/4 : ℝ)) : ℂ)
  have hode_re : (u^2/4) * HRe σ u + ((σ:ℝ)+1) * GRe σ u - FRe σ u = 0 := by
    have h := congrArg Complex.re hode
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h
    simpa [HRe, GRe, FRe, HGF, ← Complex.ofReal_pow, ← Complex.ofReal_div] using h
  unfold Bessel.besselRes
  rw [hI1, hI2, show (fun v : ℝ => IνR σ v) u = Real.rpow (u/2) σ * FRe σ u from rfl]
  have hH : HRe σ u = (4/u^2) * (FRe σ u - ((σ:ℝ)+1) * GRe σ u) := by
    have h := hode_re
    field_simp [ne_of_gt hu] at h ⊢
    linarith
  rw [ha1, ha2]
  field_simp
  ring_nf
  rw [hH]
  field_simp
  ring

lemma besselRes_linear {ν u : ℝ} {f g : ℝ → ℝ} {c f1 g1 f2 g2 : ℝ}
    (hf1 : HasDerivAt f f1 u) (hg1 : HasDerivAt g g1 u)
    (hf2 : HasDerivAt (deriv f) f2 u) (hg2 : HasDerivAt (deriv g) g2 u)
    (hfe : ∀ᶠ v : ℝ in 𝓝 u, DifferentiableAt ℝ f v)
    (hge : ∀ᶠ v : ℝ in 𝓝 u, DifferentiableAt ℝ g v) :
    Bessel.besselRes ν (fun v : ℝ => c * (f v - g v)) u
      = c * (Bessel.besselRes ν f u - Bessel.besselRes ν g u) := by
  have hL1 : deriv (fun v : ℝ => c * (f v - g v)) u = c * (f1 - g1) := by
    have h := (hf1.sub hg1).const_mul c
    simpa [mul_sub] using h.deriv
  have hfun : deriv (fun v : ℝ => c * (f v - g v))
      =ᶠ[𝓝 u] (fun v : ℝ => c * (deriv f v - deriv g v)) := by
    filter_upwards [hfe, hge] with v hfv hgv
    rw [deriv_const_mul_field]
    congr 1
    change deriv (f - g) v = deriv f v - deriv g v
    exact deriv_sub hfv hgv
  have hF2 : HasDerivAt (fun v : ℝ => c * (deriv f v - deriv g v)) (c * (f2 - g2)) u := by
    have h := (hf2.sub hg2).const_mul c
    simpa [mul_sub] using h
  have hL2 : deriv (deriv (fun v : ℝ => c * (f v - g v))) u = c * (f2 - g2) := by
    rw [hfun.deriv_eq]
    exact hF2.deriv
  unfold Bessel.besselRes
  rw [hL1, hL2]
  rw [← hf1.deriv, ← hg1.deriv, ← hf2.deriv, ← hg2.deriv]
  ring

theorem besselRes_KνR {ν : ℝ} (hν : 0 < ν) (hsin : Real.sin (Real.pi*ν) ≠ 0)
    (h_nonint : ∀ k m : ℕ, ν ≠ 1 + (k:ℝ) + m) {u : ℝ} (hu : 0 < u) :
    Bessel.besselRes ν (fun v : ℝ => KνR ν v) u = 0 := by
  have hνc : ∀ k m : ℕ, ν ≠ -(1 + (k:ℝ) + m) := by
    intro k m h
    have : (0:ℝ) < ν + 1 + k + m := by positivity
    linarith
  have hnegc : ∀ k m : ℕ, -ν ≠ -(1 + (k:ℝ) + m) := by
    intro k m h
    apply h_nonint k m
    linarith
  set c : ℝ := (Real.pi/2) / Real.sin (Real.pi*ν) with hc
  set f : ℝ → ℝ := fun v => IνR (-ν) v with hfdef
  set g : ℝ → ℝ := fun v => IνR ν v with hgdef
  have hev : ∀ᶠ v : ℝ in 𝓝 u, 0 < v := isOpen_Ioi.mem_nhds hu
  have hfe : ∀ᶠ v : ℝ in 𝓝 u, DifferentiableAt ℝ f v := by
    filter_upwards [hev] with v hv
    exact (hasDerivAt_IνR' (σ := -ν) hv).differentiableAt
  have hge : ∀ᶠ v : ℝ in 𝓝 u, DifferentiableAt ℝ g v := by
    filter_upwards [hev] with v hv
    exact (hasDerivAt_IνR' (σ := ν) hv).differentiableAt
  have hf2 := by
    have hform := hasDerivAt_IνR'' (σ := -ν) hu
    have heq : (fun v : ℝ => ((-ν/2) * Real.rpow (v/2) ((-ν)-1)) * FRe (-ν) v
        + Real.rpow (v/2) (-ν) * (GRe (-ν) v * (v/2)))
        =ᶠ[𝓝 u] deriv (fun w : ℝ => IνR (-ν) w) := by
      filter_upwards [hev] with v hv
      exact ((hasDerivAt_IνR' (σ := -ν) hv).deriv).symm
    exact hform.congr_of_eventuallyEq heq.symm
  have hg2 := by
    have hform := hasDerivAt_IνR'' (σ := ν) hu
    have heq : (fun v : ℝ => ((ν/2) * Real.rpow (v/2) (ν-1)) * FRe ν v
        + Real.rpow (v/2) ν * (GRe ν v * (v/2)))
        =ᶠ[𝓝 u] deriv (fun w : ℝ => IνR ν w) := by
      filter_upwards [hev] with v hv
      exact ((hasDerivAt_IνR' (σ := ν) hv).deriv).symm
    exact hform.congr_of_eventuallyEq heq.symm
  have hlin := besselRes_linear (ν := ν) (u := u) (c := c)
    (hasDerivAt_IνR' (σ := -ν) hu) (hasDerivAt_IνR' (σ := ν) hu)
    hf2 hg2 hfe hge
  have h1 : Bessel.besselRes ν f u = 0 := by
    have h0 := besselRes_IνR (σ := -ν) hnegc hu
    unfold Bessel.besselRes at h0 ⊢
    have hsq : ((-ν:ℝ)^2) = ν^2 := by ring
    rw [hsq] at h0
    simpa [f] using h0
  have h2 : Bessel.besselRes ν g u = 0 := by
    have h0 := besselRes_IνR (σ := ν) hνc hu
    unfold Bessel.besselRes at h0 ⊢
    simpa [g] using h0
  have hK : (fun v : ℝ => KνR ν v) = fun v : ℝ => c * (f v - g v) := rfl
  rw [hK, hlin, h1, h2]
  ring

end BesselExpansion
end GKP

namespace PaperProgress

theorem massiveDimension_strict_increasing_on_nonnegative
    {first second : ℝ} (hfirst : 0 ≤ first) (horder : first < second) :
    massiveDimension first < massiveDimension second := by
  unfold massiveDimension
  apply add_lt_add_right
  apply Real.sqrt_lt_sqrt
  · positivity
  · nlinarith

end PaperProgress


namespace PaperProgress

theorem massiveDimension_strictMonoOn_nonnegative :
    StrictMonoOn massiveDimension (Set.Ici (0 : ℝ)) := by
  intro first hfirst second hsecond horder
  exact massiveDimension_strict_increasing_on_nonnegative hfirst horder

theorem massiveDimension_injectiveOn_nonnegative :
    Set.InjOn massiveDimension (Set.Ici (0 : ℝ)) :=
  massiveDimension_strictMonoOn_nonnegative.injOn

end PaperProgress
