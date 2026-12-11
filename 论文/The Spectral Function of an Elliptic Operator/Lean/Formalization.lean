import Mathlib

namespace Source_009

noncomputable def hf_n0038 {X Y : Type*} [MeasurableSpace X] (δ : ℝ → ℂ) (q : X → ℝ → Y → ℝ → ℂ) (x : X) (y : Y) (frequency : ℝ) : ℂ :=
  ∫ t : ℝ, δ t * q x t y frequency * Complex.exp (Complex.I * (t * frequency))

end Source_009

namespace PaperExtension

def node_n0001_spectralRemainder
    {Space : Type*}
    (spectralDiagonal leadingTerm : Space → ℝ → ℝ)
    (point : Space) (frequency : ℝ) : ℝ :=
  spectralDiagonal point frequency - leadingTerm point frequency

end PaperExtension

namespace PaperProgress

theorem spectralDiagonal_eq_leading_add_remainder
    {Space : Type*}
    (spectralDiagonal leadingTerm : Space → ℝ → ℝ)
    (point : Space) (frequency : ℝ) :
    spectralDiagonal point frequency =
      leadingTerm point frequency +
        PaperExtension.node_n0001_spectralRemainder
          spectralDiagonal leadingTerm point frequency := by
  unfold PaperExtension.node_n0001_spectralRemainder
  ring

end PaperProgress

namespace PaperProgress

theorem spectralIntegral_zeroCutoff
    {X Y : Type*} [MeasurableSpace X]
    (kernel : X → ℝ → Y → ℝ → ℂ)
    (x : X) (y : Y) (frequency : ℝ) :
    Source_009.hf_n0038 (fun _ => 0) kernel x y frequency = 0 := by
  simp [Source_009.hf_n0038]

end PaperProgress

namespace PaperProgress

theorem spectralIntegral_norm_le_unmodulated
    {X Y : Type*} [MeasurableSpace X]
    (cutoff : ℝ → ℂ) (kernel : X → ℝ → Y → ℝ → ℂ)
    (x : X) (y : Y) (frequency : ℝ) :
    ‖Source_009.hf_n0038 cutoff kernel x y frequency‖ ≤
      ∫ t : ℝ, ‖cutoff t * kernel x t y frequency‖ := by
  unfold Source_009.hf_n0038
  calc
    ‖∫ t : ℝ, cutoff t * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency))‖ ≤
      ∫ t : ℝ, ‖cutoff t * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖cutoff t * kernel x t y frequency‖ := by
      congr 1
      funext t
      have hreal : (t : ℂ) * (frequency : ℂ) =
          ((t * frequency : ℝ) : ℂ) := by norm_cast
      rw [norm_mul, hreal, Complex.norm_exp_I_mul_ofReal, mul_one]

end PaperProgress

namespace PaperProgress

theorem spectralIntegral_cutoff_difference
    {X Y : Type*} [MeasurableSpace X]
    (first second : ℝ → ℂ)
    (kernel : X → ℝ → Y → ℝ → ℂ)
    (x : X) (y : Y) (frequency : ℝ)
    (hfirst : MeasureTheory.Integrable
      (fun t : ℝ => first t * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency))))
    (hsecond : MeasureTheory.Integrable
      (fun t : ℝ => second t * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency)))) :
    ‖Source_009.hf_n0038 first kernel x y frequency -
      Source_009.hf_n0038 second kernel x y frequency‖ ≤
      ∫ t : ℝ, ‖(first t - second t) * kernel x t y frequency‖ := by
  have hdifference :
      Source_009.hf_n0038 first kernel x y frequency -
        Source_009.hf_n0038 second kernel x y frequency =
      Source_009.hf_n0038 (fun t => first t - second t)
        kernel x y frequency := by
    unfold Source_009.hf_n0038
    rw [← MeasureTheory.integral_sub hfirst hsecond]
    congr 1
    funext t
    ring
  rw [hdifference]
  exact spectralIntegral_norm_le_unmodulated
    (fun t => first t - second t) kernel x y frequency

end PaperProgress

namespace PaperProgress

theorem spectralIntegral_cutoff_add
    {X Y : Type*} [MeasurableSpace X]
    (first second : ℝ → ℂ)
    (kernel : X → ℝ → Y → ℝ → ℂ)
    (x : X) (y : Y) (frequency : ℝ)
    (hfirst : MeasureTheory.Integrable
      (fun t : ℝ => first t * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency))))
    (hsecond : MeasureTheory.Integrable
      (fun t : ℝ => second t * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency)))) :
    Source_009.hf_n0038 (fun t => first t + second t)
      kernel x y frequency =
    Source_009.hf_n0038 first kernel x y frequency +
      Source_009.hf_n0038 second kernel x y frequency := by
  unfold Source_009.hf_n0038
  have hpointwise :
      (fun t : ℝ => (first t + second t) * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency))) =
      (fun t : ℝ => first t * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency))) +
      (fun t : ℝ => second t * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency))) := by
    funext t
    simp only [Pi.add_apply]
    ring
  rw [hpointwise, MeasureTheory.integral_add' hfirst hsecond]

end PaperProgress

namespace PaperProgress

theorem spectralIntegral_cutoff_scale
    {X Y : Type*} [MeasurableSpace X]
    (scale : ℂ) (cutoff : ℝ → ℂ)
    (kernel : X → ℝ → Y → ℝ → ℂ)
    (x : X) (y : Y) (frequency : ℝ) :
    Source_009.hf_n0038 (fun t => scale * cutoff t)
      kernel x y frequency =
    scale * Source_009.hf_n0038 cutoff kernel x y frequency := by
  unfold Source_009.hf_n0038
  have hpointwise :
      (fun t : ℝ => (scale * cutoff t) * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency))) =
      (fun t : ℝ => scale * (cutoff t * kernel x t y frequency *
        Complex.exp (Complex.I * (t * frequency)))) := by
    funext t
    ring
  rw [hpointwise, MeasureTheory.integral_const_mul]

end PaperProgress
