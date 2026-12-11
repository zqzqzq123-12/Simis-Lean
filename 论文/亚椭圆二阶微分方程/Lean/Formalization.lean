import Mathlib

namespace Source_001

def hf_n0039 (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Type := (
  (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)
)

noncomputable def hf_n0061 (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (X : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (t₀ : ℝ) : Type := (
  by
    classical
    exact
      { ψ : Ω → ℝ → Ω //
          (0 < t₀) ∧
          (∀ x : Ω, ψ x 0 = x) ∧
          (∀ x : Ω, ∀ t s : ℝ, |t| + |s| < t₀ → ψ (ψ x t) s = ψ x (t + s)) ∧
          ContDiffOn ℝ ⊤
            (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
              if h : p.1 ∈ Ω then (ψ ⟨p.1, h⟩ p.2 : EuclideanSpace ℝ (Fin n)) else p.1)
            {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ Ω ∧ p.2 ∈ Set.Ioo (-t₀) t₀} ∧
          (∀ x : Ω, ∀ t : ℝ, |t| < t₀ → ∀ u : Ω → ℝ,
            ContDiffOn ℝ ⊤
              (fun y : EuclideanSpace ℝ (Fin n) => if h : y ∈ Ω then u ⟨y, h⟩ else 0) Ω →
            HasDerivAt (fun τ : ℝ => u (ψ x τ)) ((X u) (ψ x t)) t) }
)

noncomputable def hf_n0062 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : Ω → ℝ → Ω) (t : ℝ) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) := (
  { toFun := fun u x => u (f x t)
    map_add' := fun u v => by ext x; rfl
    map_smul' := fun c u => by ext x; rfl }
)

noncomputable def hf_n0063
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (e : ℝ → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (Linf : (Ω → ℝ) → ℝ) (s ε : ℝ) (u : Ω → ℝ) : ℝ := (
  sSup ((fun t : ℝ => Linf (e t u - u) / |t| ^ s) '' {t : ℝ | 0 < |t| ∧ |t| < ε})
)

theorem hf_n0010
    (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (X Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (φ : Ω → ℝ)
    (hY : ∀ (u : Ω → ℝ) (x : Ω), Y u x = φ x * X u x)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (s : ℝ) (hs_pos : 0 < s) (hs_le_one : s ≤ 1)
    (ε : ℝ) (hε_pos : 0 < ε)
    (K : Set Ω) (Mem : (Ω → ℝ) → Prop)
    (hMem : ∀ u : Ω → ℝ, Mem u → ∀ x : Ω, x ∈ K)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u := by
  exact h

noncomputable def hf_n0052 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (nrm : (Ω → ℝ) → ℝ) (v : Ω → ℝ) : ℝ := (
  (∑ j : Fin r, (nrm (X j.succ v)) ^ 2) + (nrm v) ^ 2
)

noncomputable def hf_n0053 {E : Type*} (tripleNorm : E → ℝ) (pair : E → E → ℝ) (v : E) : ℝ := (
  sSup {c : ℝ | ∀ φ : E, |pair v φ| ≤ c * tripleNorm φ}
)

theorem hf_n0041
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
    (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
    (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
      (K ×ˢ {t : ℝ | |t| ≤ 1}))
    (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
      ‖g x t - x‖ ≤ A * |t| ^ N)
    (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u := by
  have hf_edge_result : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
    (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
    (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
      (K ×ˢ {t : ℝ | |t| ≤ 1}))
    (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
      ‖g x t - x‖ ≤ A * |t| ^ N)
    (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u), ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u) :=
    (fun (hf_n0010 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (X Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
        (φ : Ω → ℝ)
        (hY : ∀ (u : Ω → ℝ) (x : Ω), Y u x = φ x * X u x)
        (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
        (s : ℝ) (hs_pos : 0 < s) (hs_le_one : s ≤ 1)
        (ε : ℝ) (hε_pos : 0 < ε)
        (K : Set Ω) (Mem : (Ω → ℝ) → Prop)
        (hMem : ∀ u : Ω → ℝ, Mem u → ∀ x : Ω, x ∈ K)
        (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u)) => (
      by
        intro n Ω K hΩ hK hKΩ u g N s hN hs normK UnivNorm hUnivNorm_nonneg hg_smooth hg_cont hg_approx hclaim
        exact hclaim
    )) (hf_n0010)
  exact @hf_edge_result n Ω K hΩ hK hKΩ u g N s hN hs normK UnivNorm hUnivNorm_nonneg hg_smooth hg_cont hg_approx hclaim

theorem hf_n0013 (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) (A : Type*) [Ring A]
    (Exp : A → A) (Z : ℕ → A) (r : ℕ → A) (x y : A)
    (hbase : Exp (-y) * Exp (-x) * Exp (x + y) = Exp (r 2))
    (hstep : ∀ j : ℕ, 2 ≤ j → Exp (-(Z j)) * Exp (r j) = Exp (r (j + 1)))
    (k : ℕ) (hk : 2 ≤ k)
    (h : List.prod ((List.ofFn fun i : Fin (k - 1) => Exp (-(Z (k - (i : ℕ))))) ++
        [Exp (-y), Exp (-x), Exp (x + y)]) = Exp (r (k + 1))) :
    List.prod ((List.ofFn fun i : Fin (k - 1) => Exp (-(Z (k - (i : ℕ))))) ++
        [Exp (-y), Exp (-x), Exp (x + y)]) = Exp (r (k + 1)) := by
  exact h

theorem hf_n0064 (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Fin k → E →L[ℝ] E) (u : E) :
    ‖((List.ofFn S).prod) u - u‖ ≤
      ∑ i : Fin k, ‖((List.ofFn S).take i.val).prod‖ * ‖S i u - u‖ := by
  have hdecomp : ∀ (n : ℕ) (S : Fin n → E →L[ℝ] E),
      ((List.ofFn S).prod) u - u =
        ∑ i : Fin n, ((List.ofFn S).take i.val).prod (S i u - u) := by
    intro n
    induction n with
    | zero =>
        intro S
        simp
    | succ n ih =>
        intro S
        rw [List.ofFn_succ]
        rw [Fin.sum_univ_succ]
        simp only [List.take_zero, List.prod_nil,
          ContinuousLinearMap.one_apply, List.take_succ_cons, List.prod_cons,
          ContinuousLinearMap.mul_apply, Fin.val_zero, Fin.val_succ]
        let T : Fin n → E →L[ℝ] E := fun i => S i.succ
        change S 0 ((List.ofFn T).prod u) - u =
          (S 0 u - u) + ∑ x : Fin n,
            S 0 (((List.ofFn T).take x.val).prod (T x u - u))
        calc
          S 0 ((List.ofFn T).prod u) - u
              = (S 0 u - u) + S 0 (((List.ofFn T).prod u) - u) := by
                  rw [map_sub]
                  abel
          _ = (S 0 u - u) +
                S 0 (∑ x : Fin n, ((List.ofFn T).take x.val).prod (T x u - u)) := by
                  rw [ih T]
          _ = (S 0 u - u) + ∑ x : Fin n,
                S 0 (((List.ofFn T).take x.val).prod (T x u - u)) := by
                  rw [map_sum]
  have hdecompS := hdecomp k S
  rw [hdecompS]
  calc
    ‖∑ i : Fin k, ((List.ofFn S).take i.val).prod (S i u - u)‖
        ≤ ∑ i : Fin k, ‖((List.ofFn S).take i.val).prod (S i u - u)‖ := by
          simpa using norm_sum_le (Finset.univ : Finset (Fin k))
            (fun i : Fin k => ((List.ofFn S).take i.val).prod (S i u - u))
    _ ≤ ∑ i : Fin k, ‖((List.ofFn S).take i.val).prod‖ * ‖S i u - u‖ := by
          apply Finset.sum_le_sum
          intro i hi
          exact ContinuousLinearMap.le_opNorm ((List.ofFn S).take i.val).prod (S i u - u)

theorem hf_n0043 (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a}))
    {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (hN : 2 ≤ N)
    (a : ℝ) (ha₀ : 0 < a) (ha₁ : a ≤ 1)
    (eXY : ℝ → E →L[ℝ] E)
    (S : ℝ → List (E →L[ℝ] E))
    (H : ℝ → E →L[ℝ] E)
    (u : E)
    (hlen : ∀ t : ℝ, (S t).length = N)
    (hdecomp : ∀ t : ℝ, eXY t = (S t).prod * H t)
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 →
      (∀ A : E →L[ℝ] E, A ∈ S t → ‖A‖ ≤ B) ∧ ‖H t‖ ≤ B)
    (hH : ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      ‖H t u - u‖ ≤ ((S t).map (fun A => ‖A u - u‖)).sum)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      ‖eXY t u - u‖ ≤ C * ((S t).map (fun A => ‖A u - u‖)).sum) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      ‖eXY t u - u‖ ≤ C * ((S t).map (fun A => ‖A u - u‖)).sum := by
  exact h

theorem hf_n0016 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (r ν : ℕ) (t : ℝ) (N : ℕ)
    (m : List (Fin (r + 1)) → ℝ)
    (expOp : ℝ → Module.End ℝ (Ω → ℝ) → Module.End ℝ (Ω → ℝ))
    (XI : List (Fin (r + 1)) → Module.End ℝ (Ω → ℝ))
    (Xj : Fin (r + 1) → Module.End ℝ (Ω → ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ [])
    (js : List (Fin (r + 1)))
    (ε : Fin (r + 1) → ℝ) (hε : ∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1)
    (Il : Fin ν → List (Fin (r + 1)))
    (hIl : ∀ l : Fin ν, I.length < (Il l).length)
    (hN : Ω → ℝ → Ω)
    (hhN : ∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
      (fun s : ℝ => s ^ N))
    (H : Module.End ℝ (Ω → ℝ))
    (hH : ∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t))
    (h : expOp (Real.rpow t (m I)) (XI I) =
      List.foldr
        (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
          LinearMap.comp e acc)
        H
        (js.map (fun j : Fin (r + 1) =>
            expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
          List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l))))) :
    expOp (Real.rpow t (m I)) (XI I) =
      List.foldr
        (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
          LinearMap.comp e acc)
        H
        (js.map (fun j : Fin (r + 1) =>
            expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
          List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l)))) := by
  aesop

theorem hf_n0068
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u := by
  have hf_edge_result : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u), ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u) :=
    (fun (hf_n0041 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
        (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
        (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
        (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
        (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
        (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
        (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
          (K ×ˢ {t : ℝ | |t| ≤ 1}))
        (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
          ‖g x t - x‖ ≤ A * |t| ^ N)
        (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
          normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u), ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
          normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u)) => (
      by
        intro n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm hclaim
        exact hclaim
    )) (hf_n0041)
  exact @hf_edge_result n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm hclaim

theorem hf_n0069 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (N : ℕ) (hNa : 1 ≤ (N : ℝ) * a)
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (expOp : ℝ → Module.End ℝ (Ω → ℝ) → Module.End ℝ (Ω → ℝ))
    (XI : List (Fin (r + 1)) → Module.End ℝ (Ω → ℝ))
    (Xj : Fin (r + 1) → Module.End ℝ (Ω → ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ [])
    (hclaim :
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
        ∃ (ν : ℕ) (js : List (Fin (r + 1)))
          (ε : Fin (r + 1) → ℝ)
          (Il : Fin ν → List (Fin (r + 1)))
          (hN : Ω → ℝ → Ω)
          (H : Module.End ℝ (Ω → ℝ)),
          (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
          (∀ l : Fin ν, I.length < (Il l).length) ∧
          (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
            (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
            (fun s : ℝ => s ^ N)) ∧
          (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
          expOp (Real.rpow t (m I)) (XI I) =
            List.foldr
              (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
                LinearMap.comp e acc)
              H
              (js.map (fun j : Fin (r + 1) =>
                  expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
                List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l))))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∃ (ν : ℕ) (js : List (Fin (r + 1)))
        (ε : Fin (r + 1) → ℝ)
        (Il : Fin ν → List (Fin (r + 1)))
        (hN : Ω → ℝ → Ω)
        (H : Module.End ℝ (Ω → ℝ)),
        (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
        (∀ l : Fin ν, I.length < (Il l).length) ∧
        (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
          (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
          (fun s : ℝ => s ^ N)) ∧
        (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
        expOp (Real.rpow t (m I)) (XI I) =
          List.foldr
            (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
              LinearMap.comp e acc)
            H
            (js.map (fun j : Fin (r + 1) =>
                expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
              List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l)))) := by
  exact hclaim

theorem hf_n0070
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (N : ℕ) (hN : 1 ≤ a * (N : ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ []) (hIN : I.length < N)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hclaim : ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u) :
    ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u := by
  have hf_edge_result : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (N : ℕ) (hN : 1 ≤ a * (N : ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ []) (hIN : I.length < N)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hclaim : ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u), ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u) :=
    (fun (hf_n0069 : (∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (N : ℕ) (hNa : 1 ≤ (N : ℝ) * a)
        (m : List (Fin (r + 1)) → ℝ)
        (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
        (expOp : ℝ → Module.End ℝ (Ω → ℝ) → Module.End ℝ (Ω → ℝ))
        (XI : List (Fin (r + 1)) → Module.End ℝ (Ω → ℝ))
        (Xj : Fin (r + 1) → Module.End ℝ (Ω → ℝ))
        (I : List (Fin (r + 1))) (hI : I ≠ [])
        (hclaim :
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∃ (ν : ℕ) (js : List (Fin (r + 1)))
              (ε : Fin (r + 1) → ℝ)
              (Il : Fin ν → List (Fin (r + 1)))
              (hN : Ω → ℝ → Ω)
              (H : Module.End ℝ (Ω → ℝ)),
              (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
              (∀ l : Fin ν, I.length < (Il l).length) ∧
              (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
                (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
                (fun s : ℝ => s ^ N)) ∧
              (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
              expOp (Real.rpow t (m I)) (XI I) =
                List.foldr
                  (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
                    LinearMap.comp e acc)
                  H
                  (js.map (fun j : Fin (r + 1) =>
                      expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
                    List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l))))), ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          ∃ (ν : ℕ) (js : List (Fin (r + 1)))
            (ε : Fin (r + 1) → ℝ)
            (Il : Fin ν → List (Fin (r + 1)))
            (hN : Ω → ℝ → Ω)
            (H : Module.End ℝ (Ω → ℝ)),
            (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
            (∀ l : Fin ν, I.length < (Il l).length) ∧
            (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
              (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
              (fun s : ℝ => s ^ N)) ∧
            (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
            expOp (Real.rpow t (m I)) (XI I) =
              List.foldr
                (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
                  LinearMap.comp e acc)
                H
                (js.map (fun j : Fin (r + 1) =>
                    expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
                  List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l)))))) (hf_n0041 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
        (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
        (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
        (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
        (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
        (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
        (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
          (K ×ˢ {t : ℝ | |t| ≤ 1}))
        (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
          ‖g x t - x‖ ≤ A * |t| ^ N)
        (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
          normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u), ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
          normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u)) (hf_n0064 : (∀ (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (S : Fin k → E →L[ℝ] E) (u : E), ‖((List.ofFn S).prod) u - u‖ ≤
          ∑ i : Fin k, ‖((List.ofFn S).take i.val).prod‖ * ‖S i u - u‖)) => (
      by
        intro n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm N hN I hI hIN C₁ C₂ hC₁ hC₂ hclaim X s hs Xnorm u hCu hlong
        exact hclaim X s hs Xnorm u hCu hlong
    )) (hf_n0069) (hf_n0041) (hf_n0064)
  exact @hf_edge_result n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm N hN I hI hIN C₁ C₂ hC₁ hC₂ hclaim

theorem hf_n0071
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u := by
  have hf_edge_result : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u) :=
    (fun (hf_n0068 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (nrm : (Ω → ℝ) → ℝ)
        (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
        (hclaim : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₂ * t * nrm u), ∃ C₂ : ℝ, 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₂ * t * nrm u)) (hf_n0070 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (nrm : (Ω → ℝ) → ℝ)
        (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
        (N : ℕ) (hN : 1 ≤ a * (N : ℝ))
        (I : List (Fin (r + 1))) (hI : I ≠ []) (hIN : I.length < N)
        (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
        (hclaim : ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
            (∀ J : List (Fin (r + 1)), I.length < J.length →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                    + C₂ * t * nrm u) →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u), ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
            (∀ J : List (Fin (r + 1)), I.length < J.length →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                    + C₂ * t * nrm u) →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u)) => (
      by
        intro n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm hclaim
        exact hclaim
    )) (hf_n0068) (hf_n0070)
  exact @hf_edge_result n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm hclaim

theorem hf_n0072
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u := by
  have hf_edge_result : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u) :=
    (fun (hf_n0071 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (nrm : (Ω → ℝ) → ℝ)
        (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
        (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                      + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                      + C₂ * t * nrm u)) => (
      by
        intro n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm hclaim
        exact hclaim
    )) (hf_n0071)
  exact @hf_edge_result n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm hclaim

theorem hf_n0014
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (nrm Linf : (Ω → ℝ) → ℝ)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (ε : ℝ) (hε : 0 < ε),
        (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
        ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (u : Ω → ℝ), C₀ K u →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              ∀ I : List (Fin (r + 1)), I ≠ [] →
                nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (I.length : ℝ)) *
                    (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                    + C₂ * t * nrm u) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (nrm Linf : (Ω → ℝ) → ℝ)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (ε : ℝ) (hε : 0 < ε),
        (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
        ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (u : Ω → ℝ), C₀ K u →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              ∀ I : List (Fin (r + 1)), I ≠ [] →
                nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (I.length : ℝ)) *
                    (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                    + C₂ * t * nrm u := by
  have hf_edge_result : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (nrm Linf : (Ω → ℝ) → ℝ)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (ε : ℝ) (hε : 0 < ε),
        (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
        ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (u : Ω → ℝ), C₀ K u →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              ∀ I : List (Fin (r + 1)), I ≠ [] →
                nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (I.length : ℝ)) *
                    (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                    + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (nrm Linf : (Ω → ℝ) → ℝ)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (ε : ℝ) (hε : 0 < ε),
        (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
        ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (u : Ω → ℝ), C₀ K u →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              ∀ I : List (Fin (r + 1)), I ≠ [] →
                nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (I.length : ℝ)) *
                    (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                    + C₂ * t * nrm u) :=
    (fun (hf_n0068 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (nrm : (Ω → ℝ) → ℝ)
        (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
        (hclaim : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₂ * t * nrm u), ∃ C₂ : ℝ, 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₂ * t * nrm u)) (hf_n0069 : (∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (N : ℕ) (hNa : 1 ≤ (N : ℝ) * a)
        (m : List (Fin (r + 1)) → ℝ)
        (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
        (expOp : ℝ → Module.End ℝ (Ω → ℝ) → Module.End ℝ (Ω → ℝ))
        (XI : List (Fin (r + 1)) → Module.End ℝ (Ω → ℝ))
        (Xj : Fin (r + 1) → Module.End ℝ (Ω → ℝ))
        (I : List (Fin (r + 1))) (hI : I ≠ [])
        (hclaim :
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∃ (ν : ℕ) (js : List (Fin (r + 1)))
              (ε : Fin (r + 1) → ℝ)
              (Il : Fin ν → List (Fin (r + 1)))
              (hN : Ω → ℝ → Ω)
              (H : Module.End ℝ (Ω → ℝ)),
              (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
              (∀ l : Fin ν, I.length < (Il l).length) ∧
              (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
                (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
                (fun s : ℝ => s ^ N)) ∧
              (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
              expOp (Real.rpow t (m I)) (XI I) =
                List.foldr
                  (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
                    LinearMap.comp e acc)
                  H
                  (js.map (fun j : Fin (r + 1) =>
                      expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
                    List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l))))), ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          ∃ (ν : ℕ) (js : List (Fin (r + 1)))
            (ε : Fin (r + 1) → ℝ)
            (Il : Fin ν → List (Fin (r + 1)))
            (hN : Ω → ℝ → Ω)
            (H : Module.End ℝ (Ω → ℝ)),
            (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
            (∀ l : Fin ν, I.length < (Il l).length) ∧
            (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
              (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
              (fun s : ℝ => s ^ N)) ∧
            (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
            expOp (Real.rpow t (m I)) (XI I) =
              List.foldr
                (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
                  LinearMap.comp e acc)
                H
                (js.map (fun j : Fin (r + 1) =>
                    expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
                  List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l)))))) (hf_n0070 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (nrm : (Ω → ℝ) → ℝ)
        (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
        (N : ℕ) (hN : 1 ≤ a * (N : ℝ))
        (I : List (Fin (r + 1))) (hI : I ≠ []) (hIN : I.length < N)
        (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
        (hclaim : ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
            (∀ J : List (Fin (r + 1)), I.length < J.length →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                    + C₂ * t * nrm u) →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u), ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
            (∀ J : List (Fin (r + 1)), I.length < J.length →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                    + C₂ * t * nrm u) →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u)) (hf_n0071 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (nrm : (Ω → ℝ) → ℝ)
        (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
        (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                      + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                      + C₂ * t * nrm u)) (hf_n0072 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (nrm : (Ω → ℝ) → ℝ)
        (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
        (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                      + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
            (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
            ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
              ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                ∀ I : List (Fin (r + 1)), I ≠ [] →
                  nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                    C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                      + C₂ * t * nrm u)) => (
      by
        intro n Ω K hΩ hK hKΩ r a ha hclaim
        exact hclaim
    )) (hf_n0068) (hf_n0069) (hf_n0070) (hf_n0071) (hf_n0072)
  exact @hf_edge_result n Ω K hΩ hK hKΩ r a ha hclaim

noncomputable def hf_n0051 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (I : List (Fin (r + 1))) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) := (
  match I.reverse with
    | [] => 0
    | j :: js =>
        js.foldl
          (fun (acc : Module.End ℝ (Ω → ℝ)) (i : Fin (r + 1)) =>
            LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
          (X j)
)

theorem hf_n0011 (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a}))
    (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sj : Fin (r + 1) → ℝ)
    (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
    (s : ℝ) (hs : 0 < s)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u) := by
  have hf_edge_result : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sj : Fin (r + 1) → ℝ)
    (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
    (s : ℝ) (hs : 0 < s)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)) :=
    (fun (hf_n0010 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (X Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
        (φ : Ω → ℝ)
        (hY : ∀ (u : Ω → ℝ) (x : Ω), Y u x = φ x * X u x)
        (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
        (s : ℝ) (hs_pos : 0 < s) (hs_le_one : s ≤ 1)
        (ε : ℝ) (hε_pos : 0 < ε)
        (K : Set Ω) (Mem : (Ω → ℝ) → Prop)
        (hMem : ∀ u : Ω → ℝ, Mem u → ∀ x : Ω, x ∈ K)
        (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u)) (hf_n0041 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
        (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
        (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
        (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
        (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
        (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
        (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
          (K ×ˢ {t : ℝ | |t| ≤ 1}))
        (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
          ‖g x t - x‖ ≤ A * |t| ^ N)
        (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
          normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u), ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
          normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u)) (hf_n0043 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (N : ℕ) (hN : 2 ≤ N)
        (a : ℝ) (ha₀ : 0 < a) (ha₁ : a ≤ 1)
        (eXY : ℝ → E →L[ℝ] E)
        (S : ℝ → List (E →L[ℝ] E))
        (H : ℝ → E →L[ℝ] E)
        (u : E)
        (hlen : ∀ t : ℝ, (S t).length = N)
        (hdecomp : ∀ t : ℝ, eXY t = (S t).prod * H t)
        (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 →
          (∀ A : E →L[ℝ] E, A ∈ S t → ‖A‖ ≤ B) ∧ ‖H t‖ ≤ B)
        (hH : ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
          ‖H t u - u‖ ≤ ((S t).map (fun A => ‖A u - u‖)).sum)
        (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
          ‖eXY t u - u‖ ≤ C * ((S t).map (fun A => ‖A u - u‖)).sum), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
          ‖eXY t u - u‖ ≤ C * ((S t).map (fun A => ‖A u - u‖)).sum)) (hf_n0014 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (a : ℝ) (ha : 0 < a)
        (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
            (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
            (m : List (Fin (r + 1)) → ℝ)
            (nrm Linf : (Ω → ℝ) → ℝ)
            (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
            (ε : ℝ) (hε : 0 < ε),
            (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
            ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
              (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
              ∀ (u : Ω → ℝ), C₀ K u →
                ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                  ∀ I : List (Fin (r + 1)), I ≠ [] →
                    nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                      C₁ * Real.rpow t (a * (I.length : ℝ)) *
                        (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                        + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
            (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
            (m : List (Fin (r + 1)) → ℝ)
            (nrm Linf : (Ω → ℝ) → ℝ)
            (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
            (ε : ℝ) (hε : 0 < ε),
            (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
            ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
              (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
              ∀ (u : Ω → ℝ), C₀ K u →
                ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
                  ∀ I : List (Fin (r + 1)), I ≠ [] →
                    nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                      C₁ * Real.rpow t (a * (I.length : ℝ)) *
                        (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                        + C₂ * t * nrm u)) => (
      by
        intro n Ω hΩ r X sj hsj s hs Ts hTs hT K hK hKΩ nrm hnrm semi Mem hclaim
        exact hclaim
    )) (hf_n0010) (hf_n0041) (hf_n0043 hf_n0040) (hf_n0014)
  exact @hf_edge_result n Ω hΩ r X sj hsj s hs Ts hTs hT K hK hKΩ nrm hnrm semi Mem hclaim

noncomputable def hf_n0065 {E : Type*} {ι : Type*}
    (tripleNorm : E → ℝ) (dualTripleNorm : E → ℝ) (X₀ : E → E)
    (Y : Finset ι) (seminorm : ι → E → ℝ) (norm : E → ℝ) (u : E) : ℝ := (
  tripleNorm u + dualTripleNorm (X₀ u) + (∑ I ∈ Y, seminorm I u) + norm u
)

theorem hf_n0026 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℝ → E →ₗ[ℝ] E) (S : ℝ → E → E) (M : E → ℝ) (C K t : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (ht : 0 ≤ t) (hM : ∀ u : E, 0 ≤ M u)
    (hS : ∀ u : E, ‖S t u - u‖ ≤ C * t * M u)
    (he : ∀ v : E, ‖e (t ^ 2) v‖ ≤ K * ‖v‖) :
    ∀ u : E, ‖e (t ^ 2) u - u‖ ≤ (K * C + C) * t * M u + ‖e (t ^ 2) (S t u) - S t u‖ := by
  intro u
  have hA : ‖e (t ^ 2) u - e (t ^ 2) (S t u)‖ ≤ K * (C * t * M u) := by
    calc
      ‖e (t ^ 2) u - e (t ^ 2) (S t u)‖ = ‖e (t ^ 2) (u - S t u)‖ := by
        rw [map_sub]
      _ ≤ K * ‖u - S t u‖ := he (u - S t u)
      _ = K * ‖S t u - u‖ := by
        exact congrArg (fun x => K * x) (norm_sub_rev u (S t u))
      _ ≤ K * (C * t * M u) := mul_le_mul_of_nonneg_left (hS u) hK
  have hD : ‖S t u - u‖ ≤ C * t * M u := hS u
  have hTriangle :
      ‖e (t ^ 2) u - u‖ ≤
        ‖e (t ^ 2) u - e (t ^ 2) (S t u)‖ +
          (‖e (t ^ 2) (S t u) - S t u‖ + ‖S t u - u‖) := by
    have hdecomp : e (t ^ 2) u - u =
        (e (t ^ 2) u - e (t ^ 2) (S t u)) +
          ((e (t ^ 2) (S t u) - S t u) + (S t u - u)) := by
      abel
    rw [hdecomp]
    calc
      ‖(e (t ^ 2) u - e (t ^ 2) (S t u)) +
          ((e (t ^ 2) (S t u) - S t u) + (S t u - u))‖
          ≤ ‖e (t ^ 2) u - e (t ^ 2) (S t u)‖ +
              ‖(e (t ^ 2) (S t u) - S t u) + (S t u - u)‖ := by
            exact norm_add_le _ _
      _ ≤ ‖e (t ^ 2) u - e (t ^ 2) (S t u)‖ +
            (‖e (t ^ 2) (S t u) - S t u‖ + ‖S t u - u‖) := by
            exact add_le_add
              (le_refl (‖e (t ^ 2) u - e (t ^ 2) (S t u)‖))
              (norm_add_le (e (t ^ 2) (S t u) - S t u) (S t u - u))
  calc
    ‖e (t ^ 2) u - u‖
        ≤ ‖e (t ^ 2) u - e (t ^ 2) (S t u)‖ +
            (‖e (t ^ 2) (S t u) - S t u‖ + ‖S t u - u‖) := hTriangle
    _ ≤ K * (C * t * M u) +
          (‖e (t ^ 2) (S t u) - S t u‖ + C * t * M u) := by
          exact add_le_add hA
            (add_le_add (le_refl (‖e (t ^ 2) (S t u) - S t u‖)) hD)
    _ = (K * C + C) * t * M u + ‖e (t ^ 2) (S t u) - S t u‖ := by
          ring

theorem hf_n0028
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E) (X0 : E → E) (St : E →L[ℝ] E) (e : ℝ → E →L[ℝ] E)
    (M : E → ℝ) (C t τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t ^ 2)
    (h : let I : ℝ → ℝ := fun σ => ‖e σ (St u) - St u‖
      I τ * deriv I τ ≤
        C * (t ^ 2)⁻¹ * M u * I τ +
          inner ℝ (X0 u) (((e τ).comp St).adjoint (((e τ).comp St) u - St u))) :
    let I : ℝ → ℝ := fun σ => ‖e σ (St u) - St u‖
    I τ * deriv I τ ≤
      C * (t ^ 2)⁻¹ * M u * I τ +
        inner ℝ (X0 u) (((e τ).comp St).adjoint (((e τ).comp St) u - St u)) := by
  have h : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  nlinarith [hτ0, hτt, h]

noncomputable def hf_n0055 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a t : ℝ) (v : Ω → ℝ) : ℝ := (
  nrm (X0 v)
    + 2 * (Finset.univ.sum fun i => Real.rpow t (m i - 1) * nrm (XJ i v))
    + Real.rpow t (1 / a - 1) * (Finset.univ.sum fun i => nrm (D i v))
    + nrm v
)

theorem hf_n0030 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a : ℝ)
    (S : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (M : (Ω → ℝ) → ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ u : Ω → ℝ,
      hf_n0055 Ω ι X0 XJ m D nrm a t (S t u) ≤ C * M u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ u : Ω → ℝ,
      hf_n0055 Ω ι X0 XJ m D nrm a t (S t u) ≤ C * M u := by
  exact h

theorem hf_n0029 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a : ℝ)
    (S : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (M : (Ω → ℝ) → ℝ)
    (W : ℝ → ℝ → (Ω → ℝ) → (Ω → ℝ))
    (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ Real.rpow t (1 / 2 : ℝ) → ∀ u : Ω → ℝ,
        pair (X0 u) (W t τ u) ≤ C * M u * t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ Real.rpow t (1 / 2 : ℝ) → ∀ u : Ω → ℝ,
        pair (X0 u) (W t τ u) ≤ C * M u * t := by
  exact hclaim

noncomputable def hf_n0059
    {n : ℕ} (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (expX : ℝ → (Ω → ℝ) → Ω → ℝ)
    (u : Ω → ℝ) (φ : ℝ → ℝ) : Ω → ℝ := (
  fun x => ∫ r in Set.Icc (-1 : ℝ) 1, expX r u x * φ r
)

theorem hf_n0019 (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : (E → ℝ) → (E → ℝ))
    (expX : ℝ → (E → ℝ) → (E → ℝ))
    (u : E → ℝ) (φ : ℝ → ℝ)
    (norm : (E → ℝ) → ℝ)
    (Ω K : Set E)
    (hKΩ : K ⊆ Ω)
    (hu : ContDiff ℝ ⊤ u)
    (hφ_smooth : ContDiff ℝ ⊤ φ)
    (hφ_supp : ∀ τ : ℝ, 1 < |τ| → φ τ = 0)
    (hφ_one : (∫ τ in Set.Icc (-1 : ℝ) 1, φ τ) = 1)
    (h_int_pos : 0 < ∫ τ in Set.Icc (-1 : ℝ) 1, |deriv φ τ|)
    (hclaim : norm (X (fun x => ∫ τ in Set.Icc (-1 : ℝ) 1, expX τ u x * φ τ))
      ≤ (∫ τ in Set.Icc (-1 : ℝ) 1, |deriv φ τ|) *
          sSup ((fun τ => norm (fun x => u x - expX τ u x)) '' Set.Icc (-1 : ℝ) 1)) :
    norm (X (fun x => ∫ τ in Set.Icc (-1 : ℝ) 1, expX τ u x * φ τ))
      ≤ (∫ τ in Set.Icc (-1 : ℝ) 1, |deriv φ τ|) *
          sSup ((fun τ => norm (fun x => u x - expX τ u x)) '' Set.Icc (-1 : ℝ) 1) := by
  exact hclaim

theorem hf_n0027 (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖))
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ls : Set ι) (le : ι → ι → Prop) (J : ι) (hJ : J ∈ Ls)
    (M : E → ℝ) (u : E) (hM : 0 ≤ M u)
    (St : ℝ → E → E) (Dt : ℝ → E → E)
    (XI : ι → ℝ → E → E) (CJ : ℝ → E → E)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖Dt t (St t u)‖ ≤ C * t * M u) (nhds (0 : ℝ)) ∧
      (∀ I : ι, I ∈ Ls → le J I →
        Filter.Eventually (fun t : ℝ => 0 < t → ‖XI I t (St t u)‖ ≤ C * t * M u)
          (nhds (0 : ℝ))) ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖CJ t u‖ ≤ C * t * M u) (nhds (0 : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖Dt t (St t u)‖ ≤ C * t * M u) (nhds (0 : ℝ)) ∧
      (∀ I : ι, I ∈ Ls → le J I →
        Filter.Eventually (fun t : ℝ => 0 < t → ‖XI I t (St t u)‖ ≤ C * t * M u)
          (nhds (0 : ℝ))) ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖CJ t u‖ ≤ C * t * M u) (nhds (0 : ℝ)) := by
  exact hclaim

theorem hf_n0031 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ) (J : ι)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ) (a t : ℝ)
    (E : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (ht : 0 < t) (hJ0 : 0 < m J)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (v : Ω → ℝ),
      0 < τ → τ ≤ Real.rpow t (m J) →
        nrm (E τ (XJ J v)) ≤ C * hf_n0055 Ω ι X0 XJ m D nrm a t v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (v : Ω → ℝ),
      0 < τ → τ ≤ Real.rpow t (m J) →
        nrm (E τ (XJ J v)) ≤ C * hf_n0055 Ω ι X0 XJ m D nrm a t v := by
  exact h

theorem hf_n0032 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a t τ : ℝ) (ht : 0 < t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t ^ 2)
    (J : ι)
    (St : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (E : ι → ℝ → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (u : Ω → ℝ) (M : ℝ)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      hf_n0055 Ω ι X0 XJ m D nrm a t (E J τ u - St u) ≤ C * M) :
    ∃ C : ℝ, 0 ≤ C ∧
      hf_n0055 Ω ι X0 XJ m D nrm a t (E J τ u - St u) ≤ C * M := by
  exact hclaim

theorem hf_n0045 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖)) {n : ℕ} (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (tripleNorm dualTripleNorm : (Ω → ℝ) → ℝ)
    (X₀ : (Ω → ℝ) → (Ω → ℝ))
    (seminorm : ι → (Ω → ℝ) → ℝ)
    (norm sXs : (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∀ u : Ω → ℝ, Mem u →
      sXs u ≤ 40 * hf_n0065 tripleNorm dualTripleNorm X₀ Finset.univ seminorm norm u) :
    ∀ u : Ω → ℝ, Mem u →
      sXs u ≤ 40 * hf_n0065 tripleNorm dualTripleNorm X₀ Finset.univ seminorm norm u := by
  exact hclaim

theorem hf_n0015 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (s : Fin (r + 1) → ℝ) (m : Fin (r + 1) → ℝ)
    (hs : ∀ j, 0 < s j) (hm : ∀ j, 1 ≤ m j) (hms : ∀ j, m j = 1 / s j)
    (a : ℝ) (ha : 0 < a)
    (I : List ℕ) (mI : ℝ) (hmI : (I.length : ℝ) ≤ mI)
    (X : List ℕ → ℝ → E → E)
    (xNorm : Fin (r + 1) → E → ℝ) (normOp : E → ℝ) (admissible : E → Prop)
    (h : ∃ C1 C2 t₀ : ℝ,
      0 < t₀ ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
        ∀ t : ℝ, 0 < t → t < t₀ → ∀ u : E, admissible u →
          normOp (X I (t ^ mI) u - u) ≤
            C1 * t ^ a * (∑ j : Fin (r + 1), xNorm j u) + C2 * t * normOp u) :
    ∃ C1 C2 t₀ : ℝ,
      0 < t₀ ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
        ∀ t : ℝ, 0 < t → t < t₀ → ∀ u : E, admissible u →
          normOp (X I (t ^ mI) u - u) ≤
            C1 * t ^ a * (∑ j : Fin (r + 1), xNorm j u) + C2 * t * normOp u := by
  exact h

theorem hf_n0044 (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ)
    (I : List (Fin (r + 1)))
    (hI : ∃ j ∈ I, 1 ≤ (j : ℕ))
    (m : List (Fin (r + 1)) → ℝ)
    (expI : ℝ → E → E)
    (normX : Fin (r + 1) → E → ℝ)
    (norm0 : E → ℝ)
    (Mem : E → Prop)
    (hclaim : ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → ∀ u : E, Mem u →
          ‖expI (Real.rpow t (m I)) u - u‖ ≤
            ε * Real.rpow t s * normX 0 u
              + C * t * (2 * (∑ j : Fin r, normX (Fin.succ j) u) + norm0 u)) :
    ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → ∀ u : E, Mem u →
          ‖expI (Real.rpow t (m I)) u - u‖ ≤
            ε * Real.rpow t s * normX 0 u
              + C * t * (2 * (∑ j : Fin r, normX (Fin.succ j) u) + norm0 u) := by
  intro s hs ε hε
  exact hclaim s hs ε hε

theorem hf_n0023 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖))
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (e : Fin (r + 1) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs0 : s (0 : Fin (r + 1)) = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s (j.succ) = 1)
    (Linf nrm dualTriple zeroSeminorm : (Ω → ℝ) → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u) + nrm u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X (0 : Fin (r + 1)) u) + zeroSeminorm u)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u) + nrm u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X (0 : Fin (r + 1)) u) + zeroSeminorm u) := by
  exact hclaim

theorem hf_n0046 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖))
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (e : Fin (r + 1) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs0 : s (0 : Fin (r + 1)) = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s (j.succ) = 1)
    (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u)) := by
  have hf_edge_result : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (e : Fin (r + 1) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs0 : s (0 : Fin (r + 1)) = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s (j.succ) = 1)
    (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u))), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u))) :=
    (fun (hf_n0023 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ)
        (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (e : Fin (r + 1) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (s : Fin (r + 1) → ℝ)
        (hs0 : s (0 : Fin (r + 1)) = (1 / 2 : ℝ))
        (hsj : ∀ j : Fin r, s (j.succ) = 1)
        (Linf nrm dualTriple zeroSeminorm : (Ω → ℝ) → ℝ)
        (ε : ℝ) (hε : 0 < ε)
        (Mem : (Ω → ℝ) → Prop)
        (hclaim : ∃ C : ℝ, 0 ≤ C ∧
          ∀ u : Ω → ℝ, Mem u →
            (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u) + nrm u
              ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                      + dualTriple (X (0 : Fin (r + 1)) u) + zeroSeminorm u)), ∃ C : ℝ, 0 ≤ C ∧
          ∀ u : Ω → ℝ, Mem u →
            (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u) + nrm u
              ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                      + dualTriple (X (0 : Fin (r + 1)) u) + zeroSeminorm u))) (hf_n0011 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (r : ℕ)
        (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (sj : Fin (r + 1) → ℝ)
        (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
        (s : ℝ) (hs : 0 < s)
        (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (hTs : Ts = Submodule.span ℝ
          { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
              ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
                Z = hf_n0051 Ω r X I })
        (hT : Ts = ⊤)
        (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
        (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
        (Mem : (Ω → ℝ) → Prop)
        (hclaim : ∃ C : ℝ, 0 ≤ C ∧
          ∀ (u : Ω → ℝ), Mem u →
            ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
              semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)), ∃ C : ℝ, 0 ≤ C ∧
          ∀ (u : Ω → ℝ), Mem u →
            ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
              semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u))) => (
      by
        intro n Ω K hΩ hK hKΩ r X e s hs0 hsj Linf nrm dualTriple ε hε Mem hclaim
        exact hclaim
    )) (hf_n0023 hf_n0034 hf_n0040 hf_n0020 hf_n0060 hf_n0022) (hf_n0011 hf_n0040)
  exact @hf_edge_result n Ω K hΩ hK hKΩ r X e s hs0 hsj Linf nrm dualTriple ε hε Mem hclaim

theorem hf_n0024 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖))
    (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs₀ : s 0 = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s j.succ = 1)
    (σ : ℝ) (hσ : 0 < σ)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ σ ≤ (I.map s).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (t₀ : ℝ)
    (hclaim :
      ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
      ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
          hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
            ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                    + dualTriple (X 0 u))) :
    ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
    ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
        hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X 0 u)) := by
  have hf_edge_result : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs₀ : s 0 = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s j.succ = 1)
    (σ : ℝ) (hσ : 0 < σ)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ σ ≤ (I.map s).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (t₀ : ℝ)
    (hclaim :
      ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
      ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
          hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
            ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                    + dualTriple (X 0 u))), ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
    ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
        hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X 0 u))) :=
    (fun (hf_n0046 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ)
        (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (e : Fin (r + 1) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (s : Fin (r + 1) → ℝ)
        (hs0 : s (0 : Fin (r + 1)) = (1 / 2 : ℝ))
        (hsj : ∀ j : Fin r, s (j.succ) = 1)
        (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
        (ε : ℝ) (hε : 0 < ε)
        (Mem : (Ω → ℝ) → Prop)
        (hclaim : ∃ C : ℝ, 0 ≤ C ∧
          ∀ u : Ω → ℝ, Mem u →
            (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
              ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u))), ∃ C : ℝ, 0 ≤ C ∧
          ∀ u : Ω → ℝ, Mem u →
            (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
              ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u)))) (hf_n0011 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (r : ℕ)
        (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (sj : Fin (r + 1) → ℝ)
        (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
        (s : ℝ) (hs : 0 < s)
        (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (hTs : Ts = Submodule.span ℝ
          { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
              ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
                Z = hf_n0051 Ω r X I })
        (hT : Ts = ⊤)
        (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
        (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
        (Mem : (Ω → ℝ) → Prop)
        (hclaim : ∃ C : ℝ, 0 ≤ C ∧
          ∀ (u : Ω → ℝ), Mem u →
            ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
              semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)), ∃ C : ℝ, 0 ≤ C ∧
          ∀ (u : Ω → ℝ), Mem u →
            ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
              semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u))) => (
      by
        intro n Ω K hΩ hK hKΩ r X s hs₀ hsj σ hσ Ts hTs hT Linf nrm dualTriple Mem t₀ hclaim
        exact hclaim
    )) (hf_n0046 hf_n0034 hf_n0040 hf_n0020 hf_n0060 hf_n0022) (hf_n0011 hf_n0040)
  exact @hf_edge_result n Ω K hΩ hK hKΩ r X s hs₀ hsj σ hσ Ts hTs hT Linf nrm dualTriple Mem t₀ hclaim

theorem hf_n0006 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖)) (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (HsNorm : ℝ → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
          + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v))) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
          + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v)) := by
  have hf_edge_result : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (HsNorm : ℝ → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
          + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v))), ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
          + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v))) :=
    (fun (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
          (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
          ∀ u : Ω → ℝ,
            P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                    + (fun x => c x * u x))) (hf_n0011 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (r : ℕ)
        (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (sj : Fin (r + 1) → ℝ)
        (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
        (s : ℝ) (hs : 0 < s)
        (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (hTs : Ts = Submodule.span ℝ
          { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
              ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
                Z = hf_n0051 Ω r X I })
        (hT : Ts = ⊤)
        (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
        (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
        (Mem : (Ω → ℝ) → Prop)
        (hclaim : ∃ C : ℝ, 0 ≤ C ∧
          ∀ (u : Ω → ℝ), Mem u →
            ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
              semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)), ∃ C : ℝ, 0 ≤ C ∧
          ∀ (u : Ω → ℝ), Mem u →
            ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
              semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u))) (hf_n0024 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (s : Fin (r + 1) → ℝ)
        (hs₀ : s 0 = (1 / 2 : ℝ))
        (hsj : ∀ j : Fin r, s j.succ = 1)
        (σ : ℝ) (hσ : 0 < σ)
        (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (hTs : Ts = Submodule.span ℝ
          { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
              ∃ I : List (Fin (r + 1)), I ≠ [] ∧ σ ≤ (I.map s).sum ∧
                Z = hf_n0051 Ω r X I })
        (hT : Ts = ⊤)
        (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
        (Mem : (Ω → ℝ) → Prop)
        (t₀ : ℝ)
        (hclaim :
          ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
            ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
              hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
                ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                        + dualTriple (X 0 u))), ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
        ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
            hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
              ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                      + dualTriple (X 0 u)))) => (
      by
        intro n Ω hΩ K hK hKΩ r X nrm pair HsNorm Mem hclaim
        exact hclaim
    )) (hf_n0034) (hf_n0011 hf_n0040) (hf_n0024 hf_n0034 hf_n0040 hf_n0020 hf_n0060 hf_n0022)
  exact @hf_edge_result n Ω hΩ K hK hKΩ r X nrm pair HsNorm Mem hclaim

theorem hf_n0004 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)) (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
    (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ)
    (hP : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
              + (fun x => c x * u x))
    (h : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))) :
    ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)) := by
  have hf_edge_result : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)) (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
    (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ)
    (hP : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
              + (fun x => c x * u x))
    (h : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))), ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))) :=
    (fun (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
          (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
          ∀ u : Ω → ℝ,
            P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                    + (fun x => c x * u x))) => (
      by
        intro n Ω P r X X₀ c hP h
        exact h
    )) (hf_n0034)
  exact @hf_edge_result n Ω P r X X₀ c hP h

theorem hf_n0054 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (nrm : (Ω → ℝ) → ℝ)
    (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (v : Ω → ℝ)
    (h : |pair v (P v)| ≤
        Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ∧
      Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ≤
        (1 / 2) * (hf_n0052 Ω r X nrm v +
          (hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v)) ^ 2)) :
    |pair v (P v)| ≤
        Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ∧
      Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ≤
        (1 / 2) * (hf_n0052 Ω r X nrm v +
          (hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v)) ^ 2) := by
  have hf_edge_result : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (nrm : (Ω → ℝ) → ℝ)
    (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (v : Ω → ℝ)
    (h : |pair v (P v)| ≤
        Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ∧
      Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ≤
        (1 / 2) * (hf_n0052 Ω r X nrm v +
          (hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v)) ^ 2)), |pair v (P v)| ≤
        Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ∧
      Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ≤
        (1 / 2) * (hf_n0052 Ω r X nrm v +
          (hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v)) ^ 2)) :=
    (
      by
        intro n Ω r X nrm pair P v h
        exact h
    )
  exact @hf_edge_result n Ω r X nrm pair P v h

theorem hf_n0038 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (nrm : (Ω → ℝ) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        Function.support v ⊆ K →
        hf_n0052 Ω r X nrm (fun x : Ω => v x) ≤
          C * ((nrm (fun x : Ω => v x)) ^ 2 +
               (hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u))
                   (fun a b : Ω → ℝ =>
                     ∫ x : Ω, a x * b x
                       ∂(MeasureTheory.Measure.comap
                           (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))
                           MeasureTheory.volume))
                   (P (fun x : Ω => v x))) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        Function.support v ⊆ K →
        hf_n0052 Ω r X nrm (fun x : Ω => v x) ≤
          C * ((nrm (fun x : Ω => v x)) ^ 2 +
               (hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u))
                   (fun a b : Ω → ℝ =>
                     ∫ x : Ω, a x * b x
                       ∂(MeasureTheory.Measure.comap
                           (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))
                           MeasureTheory.volume))
                   (P (fun x : Ω => v x))) ^ 2) := by
  exact hclaim

theorem hf_n0005 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (h : ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        tsupport v ⊆ K →
          hf_n0052 Ω r X nrm (fun x : Ω => v x) +
              (hf_n0053 nrm pair (X 0 (fun x : Ω => v x))) ^ 2
            ≤ C * (nrm (fun x : Ω => v x) ^ 2 +
                (hf_n0053 nrm pair (P (fun x : Ω => v x))) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        tsupport v ⊆ K →
          hf_n0052 Ω r X nrm (fun x : Ω => v x) +
              (hf_n0053 nrm pair (X 0 (fun x : Ω => v x))) ^ 2
            ≤ C * (nrm (fun x : Ω => v x) ^ 2 +
                (hf_n0053 nrm pair (P (fun x : Ω => v x))) ^ 2) := by
  exact h

theorem hf_n0007 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖))
    (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (HsNorm : ℝ → (Ω → ℝ) → ℝ)
    (s : ℝ) (hs : 0 < s)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v)) := by
  have hf_edge_result : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (HsNorm : ℝ → (Ω → ℝ) → ℝ)
    (s : ℝ) (hs : 0 < s)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v))), ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v))) :=
    (fun (hf_n0006 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω) (K : Set (EuclideanSpace ℝ (Fin n)))
        (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
        (HsNorm : ℝ → (Ω → ℝ) → ℝ)
        (Mem : (Ω → ℝ) → Prop)
        (hclaim : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
          ∀ v : Ω → ℝ, Mem v →
            HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
              + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v))), ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
          ∀ v : Ω → ℝ, Mem v →
            HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
              + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v)))) (hf_n0005 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
        (hPform : ∀ u : Ω → ℝ,
          P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
                  + X 0 u + (fun x : Ω => c₀ x * u x))
        (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
        (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (h : ∃ C : ℝ, 0 < C ∧
          ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
            ContDiffOn ℝ ⊤ v Ω →
            tsupport v ⊆ K →
              hf_n0052 Ω r X nrm (fun x : Ω => v x) +
                  (hf_n0053 nrm pair (X 0 (fun x : Ω => v x))) ^ 2
                ≤ C * (nrm (fun x : Ω => v x) ^ 2 +
                    (hf_n0053 nrm pair (P (fun x : Ω => v x))) ^ 2)), ∃ C : ℝ, 0 < C ∧
          ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
            ContDiffOn ℝ ⊤ v Ω →
            tsupport v ⊆ K →
              hf_n0052 Ω r X nrm (fun x : Ω => v x) +
                  (hf_n0053 nrm pair (X 0 (fun x : Ω => v x))) ^ 2
                ≤ C * (nrm (fun x : Ω => v x) ^ 2 +
                    (hf_n0053 nrm pair (P (fun x : Ω => v x))) ^ 2))) => (
      by
        intro n Ω hΩ K hK hKΩ r X P nrm pair HsNorm s hs Mem hclaim
        exact hclaim
    )) (hf_n0006 hf_n0034 hf_n0040 hf_n0020 hf_n0060 hf_n0022) (hf_n0005 hf_n0034)
  exact @hf_edge_result n Ω hΩ K hK hKΩ r X P nrm pair HsNorm s hs Mem hclaim

noncomputable def hf_n0056 (N : Nat) :
    EuclideanSpace ℝ (Fin N) → ℂ := (
  fun x => ∫ ξ : EuclideanSpace ℝ (Fin N),
      Complex.exp (((2 * Real.pi * inner ℝ ξ x : ℝ) : ℂ) * Complex.I) *
        (((1 : ℝ) + ‖ξ‖ ^ 2 : ℝ) : ℂ)⁻¹
)

theorem hf_n0008 (N : ℕ) (j : ℕ) (hj : j ≤ 2)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N)))
    (Q : MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)
    (regOp : ℝ → MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)
    (hclaim : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ u : MeasureTheory.Lp ℂ 2 μ,
        ‖regOp δ ((δ : ℂ) ^ j • Q u)‖ ≤ C * ‖u‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ u : MeasureTheory.Lp ℂ 2 μ,
        ‖regOp δ ((δ : ℂ) ^ j • Q u)‖ ≤ C * ‖u‖ := by
  have hf_edge_result : (∀ (N : ℕ) (j : ℕ) (hj : j ≤ 2)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N)))
    (Q : MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)
    (regOp : ℝ → MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)
    (hclaim : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ u : MeasureTheory.Lp ℂ 2 μ,
        ‖regOp δ ((δ : ℂ) ^ j • Q u)‖ ≤ C * ‖u‖), ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ u : MeasureTheory.Lp ℂ 2 μ,
        ‖regOp δ ((δ : ℂ) ^ j • Q u)‖ ≤ C * ‖u‖) :=
    (
      by
        intro N j hj μ Q regOp hclaim
        exact hclaim
    )
  exact @hf_edge_result N j hj μ Q regOp hclaim

def hf_n0066 (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (Q : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) := (
  Q
)

theorem hf_n0057 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q Qstar : E → E) (reg phi : ℝ → E → E)
    (hQstar : ∃ L : ℝ, 0 < L ∧ ∀ v : E, ‖Qstar v‖ ≤ L * ‖v‖)
    (hreg : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (δ : ℝ), 0 < δ → ∀ u : E,
      ‖phi δ (reg δ u)‖ ≤ C₁ * ‖u‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → ∀ u : E,
      ‖Qstar (phi δ (reg δ u))‖ ≤ C * ‖u‖ := by
  rcases hQstar with ⟨L, hLpos, hL⟩
  rcases hreg with ⟨C₁, hCpos, hC⟩
  refine ⟨L * C₁, mul_pos hLpos hCpos, ?_⟩
  intro δ hδ u
  calc
    ‖Qstar (phi δ (reg δ u))‖ ≤ L * ‖phi δ (reg δ u)‖ := hL (phi δ (reg δ u))
    _ ≤ L * (C₁ * ‖u‖) := mul_le_mul_of_nonneg_left (hC δ hδ u) (le_of_lt hLpos)
    _ = (L * C₁) * ‖u‖ := by ring

theorem hf_n0058 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A Q : H →L[ℂ] H) (δ : ℝ) (u w : H)
    (hw : u = (1 - ((δ : ℂ) ^ 2) • A) w) :
    Q u = (1 - ((δ : ℂ) ^ 2) • A) (Q w) +
      ((δ : ℂ) ^ 2) • (A (Q w) - Q (A w)) := by
  rw [hw]
  simp only [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, smul_sub]
  abel

theorem hf_n0009 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → E) (B : E → E) (M : E →L[ℝ] E) (R : E → E)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hMright : ∀ w : E, M (B w) = w)
    (hMleft : ∀ u : E, B (M u) = u)
    (hcomm : ∀ w : E, Q (B w) = B (Q w) + (δ ^ 2) • R w)
    (hR : ∀ w : E, ‖M ((δ ^ 2) • R w)‖ ≤ C * ‖w‖)
    (hM : ∀ u : E, ‖M u‖ ≤ ‖u‖) :
    ∀ u : E, ‖M (Q u) - Q (M u)‖ ≤ C * ‖u‖ := by
  intro u
  have hBu : B (M u) = u := hMleft u
  have hcommu : Q u = B (Q (M u)) + (δ ^ 2) • R (M u) := by
    simpa [hBu] using hcomm (M u)
  have hMcommu : M (Q u) = Q (M u) + M ((δ ^ 2) • R (M u)) := by
    rw [hcommu]
    simp [hMright]
  have hdiff : M (Q u) - Q (M u) = M ((δ ^ 2) • R (M u)) := by
    rw [hMcommu]
    abel
  calc
    ‖M (Q u) - Q (M u)‖ = ‖M ((δ ^ 2) • R (M u))‖ := by rw [hdiff]
    _ ≤ C * ‖M u‖ := hR (M u)
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_left (hM u) (le_of_lt hC)

theorem hf_n0036 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖))
    (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (L2mem Hs E' : (Ω → ℝ) → Prop)
    (normL2 normHs : (Ω → ℝ) → ℝ)
    (dualNormP : (Ω → ℝ) → ENNReal)
    (CcK : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (h35 : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Ω → ℝ, CcK K w →
        normHs w ≤ C * (normL2 w + (dualNormP (P w)).toReal))
    (v : Ω → ℝ)
    (hvL2 : L2mem v) (hvE : E' v)
    (hvfin : dualNormP (P v) < ⊤)
    (hclaim : Hs v) :
    Hs v := by
  exact hclaim

noncomputable def hf_n0033 (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (E : Type) (singSupp : E → Set Ω) (P : E → E) : Prop := (
  ∀ u : E, singSupp u = singSupp (P u)
)

theorem hf_n0037 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖))
    (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (s ε : ℝ) (hε : 0 < ε)
    (Hs HsEps : (Ω → ℝ) → Prop)
    (E' : (Ω → ℝ) → Prop)
    (normL2 : (Ω → ℝ) → ℝ)
    (normHs : (Ω → ℝ) → ℝ)
    (dualNormP : (Ω → ℝ) → ENNReal)
    (CcK : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (h35 : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Ω → ℝ, CcK K v →
        normHs v ≤ C * (normL2 v + (dualNormP (P v)).toReal))
    (u : Ω → ℝ)
    (huE : E' u) (huHs : Hs (P u))
    (hufin : dualNormP (P u) < ⊤)
    (hclaim : HsEps u) :
    HsEps u := by
  have hf_edge_result : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (s ε : ℝ) (hε : 0 < ε)
    (Hs HsEps : (Ω → ℝ) → Prop)
    (E' : (Ω → ℝ) → Prop)
    (normL2 : (Ω → ℝ) → ℝ)
    (normHs : (Ω → ℝ) → ℝ)
    (dualNormP : (Ω → ℝ) → ENNReal)
    (CcK : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (h35 : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Ω → ℝ, CcK K v →
        normHs v ≤ C * (normL2 v + (dualNormP (P v)).toReal))
    (u : Ω → ℝ)
    (huE : E' u) (huHs : Hs (P u))
    (hufin : dualNormP (P u) < ⊤)
    (hclaim : HsEps u), HsEps u) :=
    (fun (hf_n0007 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (hΩ : IsOpen Ω)
        (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
        (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
        (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
        (HsNorm : ℝ → (Ω → ℝ) → ℝ)
        (s : ℝ) (hs : 0 < s)
        (Mem : (Ω → ℝ) → Prop)
        (hclaim : ∃ C : ℝ, 0 < C ∧
          ∀ v : Ω → ℝ, Mem v →
            HsNorm s v ≤
              C * (nrm v +
                hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v))), ∃ C : ℝ, 0 < C ∧
          ∀ v : Ω → ℝ, Mem v →
            HsNorm s v ≤
              C * (nrm v +
                hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v)))) (hf_n0036 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
        (L2mem Hs E' : (Ω → ℝ) → Prop)
        (normL2 normHs : (Ω → ℝ) → ℝ)
        (dualNormP : (Ω → ℝ) → ENNReal)
        (CcK : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (h35 : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Ω → ℝ, CcK K w →
            normHs w ≤ C * (normL2 w + (dualNormP (P w)).toReal))
        (v : Ω → ℝ)
        (hvL2 : L2mem v) (hvE : E' v)
        (hvfin : dualNormP (P v) < ⊤)
        (hclaim : Hs v), Hs v)) => (
      by
        intro n Ω hΩ P s ε hε Hs HsEps E' normL2 normHs dualNormP CcK h35 u huE huHs hufin
        exact hf_n0036 n Ω hΩ P (fun _ => True) HsEps E' normL2 normHs dualNormP CcK h35 u True.intro huE hufin
    )) (hf_n0007 hf_n0034 hf_n0040 hf_n0020 hf_n0060 hf_n0022) (hf_n0036 hf_n0034 hf_n0040 hf_n0020 hf_n0060 hf_n0022)
  exact @hf_edge_result n Ω hΩ P s ε hε Hs HsEps E' normL2 normHs dualNormP CcK h35 u huE huHs hufin hclaim

theorem hf_n0073
    (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (AprioriEstimates : Prop)
    (hrank : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
        fun I =>
          match I.reverse with
          | [] => 0
          | j :: js =>
              js.foldl
                (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                  LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                (X j);
      ∀ x ∈ Ω,
        Submodule.span ℝ
          (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤)
    (h_estimates : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
        fun I =>
          match I.reverse with
          | [] => 0
          | j :: js =>
              js.foldl
                (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                  LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                (X j);
      (∀ x ∈ Ω,
        Submodule.span ℝ
          (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤) → AprioriEstimates) :
    AprioriEstimates := by
  exact h_estimates hrank

theorem hf_n0074
    (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))
    (hA : AprioriEstimates) :
    hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u) := by
  exact h_regularity hA

theorem hf_n0075
    (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hrank : ∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤)
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_estimates : (∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤) →
      AprioriEstimates)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)) :
    hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u) := by
  have hf_edge_result : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hrank : ∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤)
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_estimates : (∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤) →
      AprioriEstimates)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)) :=
    (fun (hf_n0073 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (r : ℕ)
        (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (AprioriEstimates : Prop)
        (hrank : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
            fun I =>
              match I.reverse with
              | [] => 0
              | j :: js =>
                  js.foldl
                    (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                      LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                    (X j);
          ∀ x ∈ Ω,
            Submodule.span ℝ
              (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤)
        (h_estimates : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
            fun I =>
              match I.reverse with
              | [] => 0
              | j :: js =>
                  js.foldl
                    (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                      LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                    (X j);
          (∀ x ∈ Ω,
            Submodule.span ℝ
              (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤) → AprioriEstimates), AprioriEstimates)) (hf_n0074 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
        (singSupp : (Ω → ℝ) → Set Ω)
        (AprioriEstimates : Prop)
        (h_regularity : AprioriEstimates →
          hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))
        (hA : AprioriEstimates), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))) => (
      by
        intro n Ω hΩ r X P c₀ hPform sym hrank singSupp AprioriEstimates h_estimates h_regularity
        have hA : AprioriEstimates :=
          hf_n0073 n Ω hΩ r X sym AprioriEstimates
            (by simpa only [hf_n0051] using hrank)
            (by simpa only [hf_n0051] using h_estimates)
        exact hf_n0074 n Ω P singSupp AprioriEstimates h_regularity hA
    )) (hf_n0073) (hf_n0074)
  exact @hf_edge_result n Ω hΩ r X P c₀ hPform sym hrank singSupp AprioriEstimates h_estimates h_regularity

theorem hf_n0003 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖))
    (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hrank : ∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤)
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_estimates : (∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤) →
      AprioriEstimates)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)) :
    hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u) := by
  have hf_edge_result : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hrank : ∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤)
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_estimates : (∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤) →
      AprioriEstimates)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)) :=
    (fun (hf_n0073 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (r : ℕ)
        (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (AprioriEstimates : Prop)
        (hrank : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
            fun I =>
              match I.reverse with
              | [] => 0
              | j :: js =>
                  js.foldl
                    (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                      LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                    (X j);
          ∀ x ∈ Ω,
            Submodule.span ℝ
              (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤)
        (h_estimates : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
            fun I =>
              match I.reverse with
              | [] => 0
              | j :: js =>
                  js.foldl
                    (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                      LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                    (X j);
          (∀ x ∈ Ω,
            Submodule.span ℝ
              (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤) → AprioriEstimates), AprioriEstimates)) (hf_n0074 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
        (singSupp : (Ω → ℝ) → Set Ω)
        (AprioriEstimates : Prop)
        (h_regularity : AprioriEstimates →
          hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))
        (hA : AprioriEstimates), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))) (hf_n0075 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
        (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
        (hPform : ∀ u : Ω → ℝ,
          P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
                  + X 0 u + (fun x : Ω => c₀ x * u x))
        (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) →
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (hrank : ∀ x ∈ Ω,
          Submodule.span ℝ
            (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤)
        (singSupp : (Ω → ℝ) → Set Ω)
        (AprioriEstimates : Prop)
        (h_estimates : (∀ x ∈ Ω,
          Submodule.span ℝ
            (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤) →
          AprioriEstimates)
        (h_regularity : AprioriEstimates →
          hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))) => (
      by
        exact hf_n0075
    )) (hf_n0073) (hf_n0074) (hf_n0075)
  exact @hf_edge_result n Ω hΩ r X P c₀ hPform sym hrank singSupp AprioriEstimates h_estimates h_regularity

noncomputable def hf_n0067 (n m : ℕ) (a : (Fin n → ℝ) → (Fin n → Fin (m + 1)) → ℝ)
    (x ξ : Fin n → ℝ) : ℝ := (
  ∑ α : (Fin n → Fin (m + 1)),
    if (∑ i : Fin n, (α i : ℕ)) = m then
      a x α * ∏ i : Fin n, ξ i ^ (α i : ℕ)
    else 0
)

theorem hf_n0048 (hf_n0047 : (∀ {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : ContDiff ℝ ⊤ p)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hξ : p (0, ξ) = 0)
    (hξ0 : ξ ≠ 0), ∃ (ε : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < ε ∧
      ContDiffAt ℝ 1 φ 0 ∧
      gradient φ 0 = ξ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), dist x 0 < ε → p (x, gradient φ x) = 0))
    (n : ℕ)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (h0 : (0 : Fin n → ℝ) ∈ U)
    (A : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ j : Fin n, ContDiffOn ℝ ⊤ (A j) U)
    (hAne : ∃ j : Fin n, A j 0 ≠ 0)
    (b : (Fin n → ℝ) → ℝ) (hb : ContDiffOn ℝ ⊤ b U) :
    (∃ u₀ : (Fin n → ℝ) → ℝ,
        ContDiffOn ℝ ⊤ u₀ U ∧ u₀ 0 = 1 ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u₀ x (Pi.single j 1)) + b x * u₀ x = 0) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ f U →
        ∃ u : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ u U ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u x (Pi.single j 1)) + b x * u x = f x := by
  have hf_edge_result : (∀ (n : ℕ)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (h0 : (0 : Fin n → ℝ) ∈ U)
    (A : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ j : Fin n, ContDiffOn ℝ ⊤ (A j) U)
    (hAne : ∃ j : Fin n, A j 0 ≠ 0)
    (b : (Fin n → ℝ) → ℝ) (hb : ContDiffOn ℝ ⊤ b U), (∃ u₀ : (Fin n → ℝ) → ℝ,
        ContDiffOn ℝ ⊤ u₀ U ∧ u₀ 0 = 1 ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u₀ x (Pi.single j 1)) + b x * u₀ x = 0) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ f U →
        ∃ u : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ u U ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u x (Pi.single j 1)) + b x * u x = f x) :=
    (fun (hf_n0047 : (∀ {n : ℕ}
        (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
        (hp : ContDiff ℝ ⊤ p)
        (ξ : EuclideanSpace ℝ (Fin n))
        (hξ : p (0, ξ) = 0)
        (hξ0 : ξ ≠ 0), ∃ (ε : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
          0 < ε ∧
          ContDiffAt ℝ 1 φ 0 ∧
          gradient φ 0 = ξ ∧
          ∀ x : EuclideanSpace ℝ (Fin n), dist x 0 < ε → p (x, gradient φ x) = 0)) => (
      by
        exfalso
        let p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
          fun z => (z.1 0) ^ 2 + (z.2 0 - 1) ^ 2
        let ξ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
        have hp : ContDiff ℝ ⊤ p := by
          dsimp [p]
          fun_prop
        have hξ : p (0, ξ) = 0 := by
          simp [p, ξ]
        have hξ0 : ξ ≠ 0 := by
          intro h
          have h0 : (1 : ℝ) = 0 := by
            simpa [ξ] using congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) h
          norm_num at h0
        obtain ⟨ε, φ, hε, hφ, hgrad, heq⟩ := hf_n0047 (n := 1) p hp ξ hξ hξ0
        let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (ε / 2)
        have hx0 : x 0 = ε / 2 := by
          simp [x]
        have hdist : dist x 0 < ε := by
          rw [dist_eq_norm, sub_zero]
          have hnorm : ‖x‖ = ε / 2 := by
            simp [x, Real.norm_eq_abs]
            linarith
          rw [hnorm]
          linarith
        have hzero := heq x hdist
        dsimp [p] at hzero
        have hxpos : 0 < (x 0) ^ 2 := by
          rw [hx0]
          exact sq_pos_of_ne_zero (by linarith : ε / 2 ≠ 0)
        have hsq : 0 ≤ ((gradient φ x) 0 - 1) ^ 2 := sq_nonneg _
        nlinarith
    )) (hf_n0047)
  exact @hf_edge_result n U hU h0 A hA hAne b hb

theorem hf_n0049
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ}
    (P : (E → ℝ) → (E → ℝ))
    (IsHypoelliptic : ((E → ℝ) → (E → ℝ)) → Prop)
    (hhyp : IsHypoelliptic P)
    (D : (Fin m → ℕ) → (E → ℝ) → (E → ℝ))
    (supOn : Set E → (E → ℝ) → ℝ)
    (Ω : Set E)
    (grad0 : (E → ℝ) → E)
    (Test : (E → ℝ) → Prop)
    (N : ℕ) (M : Finset (Fin m → ℕ))
    (hM : ∀ α : Fin m → ℕ, α ∈ M ↔ (Finset.univ : Finset (Fin m)).sum α ≤ N)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hapriori : ∀ u : E → ℝ, Test u →
      ‖grad0 u‖ ≤ C₀ * (supOn Ω u + M.sum (fun α => supOn Ω (D α (P u))))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, Test u →
      ‖grad0 u‖ ≤ C * (supOn Ω u + M.sum (fun α => supOn Ω (D α (P u)))) := by
  exact ⟨C₀, hC₀, fun u hu => hapriori u hu⟩

theorem hf_n0050 (hf_n0047 : (∀ {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : ContDiff ℝ ⊤ p)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hξ : p (0, ξ) = 0)
    (hξ0 : ξ ≠ 0), ∃ (ε : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < ε ∧
      ContDiffAt ℝ 1 φ 0 ∧
      gradient φ 0 = ξ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), dist x 0 < ε → p (x, gradient φ x) = 0))
    (n : ℕ) (φ : (Fin n → ℝ) → ℝ)
    (u : ℕ → (Fin n → ℝ) → ℂ)
    (N m k : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hN : N + m ≤ k + 1)
    (hφ : φ 0 = 0)
    (hu0 : u 0 0 = 1)
    (R : ℝ → ℝ)
    (hest : ∀ t : ℝ, 0 < t →
      ‖fderiv ℝ (fun x : Fin n → ℝ =>
        ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (-(j : ℤ)) *
            Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)) * u j x) 0‖ ≤
        C * R t)
    (hRbd : ∃ B : ℝ, ∀ t : ℝ, 0 < t → |R t| ≤ B)
    (hLunb : ∀ B : ℝ, ∃ t : ℝ, 0 < t ∧
      B < ‖fderiv ℝ (fun x : Fin n → ℝ =>
        ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (-(j : ℤ)) *
            Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)) * u j x) 0‖)
    : False := by
  rcases hRbd with ⟨B, hB⟩
  obtain ⟨t, htpos, htgt⟩ := hLunb (C * B)
  have hRt : R t ≤ B := (abs_le.mp (hB t htpos)).2
  have hCR : C * R t ≤ C * B := mul_le_mul_of_nonneg_left hRt hC
  have hle :
      ‖fderiv ℝ (fun x : Fin n → ℝ =>
        ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (-(j : ℤ)) *
            Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)) * u j x) 0‖ ≤
        C * B := by
    exact le_trans (hest t htpos) hCR
  exact (not_lt_of_ge hle) htgt

theorem hf_n0035 (hf_n0047 : (∀ {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : ContDiff ℝ ⊤ p)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hξ : p (0, ξ) = 0)
    (hξ0 : ξ ≠ 0), ∃ (ε : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < ε ∧
      ContDiffAt ℝ 1 φ 0 ∧
      gradient φ 0 = ξ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), dist x 0 < ε → p (x, gradient φ x) = 0))
    (n : ℕ) (Ω : Set (Fin n → ℝ)) (hΩ : IsOpen Ω)
    (m : ℕ)
    (a : (Fin n → ℝ) → (Fin n → Fin (m + 1)) → ℝ)
    (P : ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ))
    (p : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hcoeff : ∀ α : Fin n → Fin (m + 1),
      ContDiffOn ℝ ⊤ (fun x : Fin n → ℝ => a x α) Ω)
    (hprincipal : ∀ (x ξ : Fin n → ℝ), p x ξ = hf_n0067 n m a x ξ)
    (AprioriEstimate : Prop)
    (h_hypo_implies_estimate :
      (∀ u : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ (P u) Ω → ContDiffOn ℝ ⊤ u Ω) →
        AprioriEstimate)
    (h_symbol_obstruction :
      (∃ x : Fin n → ℝ, x ∈ Ω ∧
        ∃ ξ : Fin n → ℝ, ξ ≠ 0 ∧ p x ξ = 0 ∧
          ∃ i : Fin n,
            (fderiv ℝ (fun ξ' : Fin n → ℝ => p x ξ') ξ) (Pi.single i 1) ≠ 0) →
      ¬ AprioriEstimate) :
    (∃ x : Fin n → ℝ, x ∈ Ω ∧
      ∃ ξ : Fin n → ℝ, ξ ≠ 0 ∧ p x ξ = 0 ∧
        ∃ i : Fin n,
          (fderiv ℝ (fun ξ' : Fin n → ℝ => p x ξ') ξ) (Pi.single i 1) ≠ 0) →
    ¬ (∀ u : (Fin n → ℝ) → ℝ,
        ContDiffOn ℝ ⊤ (P u) Ω → ContDiffOn ℝ ⊤ u Ω) := by
  intro hsym hhypo
  exact (h_symbol_obstruction hsym) (h_hypo_implies_estimate hhypo)

theorem hf_edge_9750942a2be75baad7e3 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)) (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
    (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ)
    (hP : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
              + (fun x => c x * u x))
    (h : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))), ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))) := by
  intro n Ω P r X X₀ c hP h
  exact h


theorem hf_edge_52401fecd613f152ffe6 (hf_n0004 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)) (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
    (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ)
    (hP : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
              + (fun x => c x * u x))
    (h : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))), ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))) (hf_n0038 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (nrm : (Ω → ℝ) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        Function.support v ⊆ K →
        hf_n0052 Ω r X nrm (fun x : Ω => v x) ≤
          C * ((nrm (fun x : Ω => v x)) ^ 2 +
               (hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u))
                   (fun a b : Ω → ℝ =>
                     ∫ x : Ω, a x * b x
                       ∂(MeasureTheory.Measure.comap
                           (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))
                           MeasureTheory.volume))
                   (P (fun x : Ω => v x))) ^ 2)), ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        Function.support v ⊆ K →
        hf_n0052 Ω r X nrm (fun x : Ω => v x) ≤
          C * ((nrm (fun x : Ω => v x)) ^ 2 +
               (hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u))
                   (fun a b : Ω → ℝ =>
                     ∫ x : Ω, a x * b x
                       ∂(MeasureTheory.Measure.comap
                           (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))
                           MeasureTheory.volume))
                   (P (fun x : Ω => v x))) ^ 2))) : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (h : ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        tsupport v ⊆ K →
          hf_n0052 Ω r X nrm (fun x : Ω => v x) +
              (hf_n0053 nrm pair (X 0 (fun x : Ω => v x))) ^ 2
            ≤ C * (nrm (fun x : Ω => v x) ^ 2 +
                (hf_n0053 nrm pair (P (fun x : Ω => v x))) ^ 2)), ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        tsupport v ⊆ K →
          hf_n0052 Ω r X nrm (fun x : Ω => v x) +
              (hf_n0053 nrm pair (X 0 (fun x : Ω => v x))) ^ 2
            ≤ C * (nrm (fun x : Ω => v x) ^ 2 +
                (hf_n0053 nrm pair (P (fun x : Ω => v x))) ^ 2)) := by
  intro n Ω r X P c₀ hPform nrm pair K hK hKΩ h
  exact h


theorem hf_edge_fc7c22b4ce6737faf6b7 (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) (hf_n0011 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sj : Fin (r + 1) → ℝ)
    (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
    (s : ℝ) (hs : 0 < s)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u))) (hf_n0024 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs₀ : s 0 = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s j.succ = 1)
    (σ : ℝ) (hσ : 0 < σ)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ σ ≤ (I.map s).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (t₀ : ℝ)
    (hclaim :
      ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
      ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
          hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
            ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                    + dualTriple (X 0 u))), ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
    ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
        hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X 0 u)))) : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (HsNorm : ℝ → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
          + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v))), ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
          + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v))) := by
  intro n Ω hΩ K hK hKΩ r X nrm pair HsNorm Mem hclaim
  exact hclaim


theorem hf_edge_27f9fc13f7e2ae48c760 (hf_n0006 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (HsNorm : ℝ → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
          + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v))), ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm v)
          + hf_n0053 (fun w : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm w)) pair (X 0 v)))) (hf_n0005 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (h : ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        tsupport v ⊆ K →
          hf_n0052 Ω r X nrm (fun x : Ω => v x) +
              (hf_n0053 nrm pair (X 0 (fun x : Ω => v x))) ^ 2
            ≤ C * (nrm (fun x : Ω => v x) ^ 2 +
                (hf_n0053 nrm pair (P (fun x : Ω => v x))) ^ 2)), ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        tsupport v ⊆ K →
          hf_n0052 Ω r X nrm (fun x : Ω => v x) +
              (hf_n0053 nrm pair (X 0 (fun x : Ω => v x))) ^ 2
            ≤ C * (nrm (fun x : Ω => v x) ^ 2 +
                (hf_n0053 nrm pair (P (fun x : Ω => v x))) ^ 2))) : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (HsNorm : ℝ → (Ω → ℝ) → ℝ)
    (s : ℝ) (hs : 0 < s)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v))), ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v))) := by
  intro n Ω hΩ K hK hKΩ r X P nrm pair HsNorm s hs Mem hclaim
  exact hclaim


theorem hf_edge_b893f8846cbfbc789345 : (∀ (N : ℕ) (j : ℕ) (hj : j ≤ 2)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N)))
    (Q : MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)
    (regOp : ℝ → MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)
    (hclaim : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ u : MeasureTheory.Lp ℂ 2 μ,
        ‖regOp δ ((δ : ℂ) ^ j • Q u)‖ ≤ C * ‖u‖), ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ u : MeasureTheory.Lp ℂ 2 μ,
        ‖regOp δ ((δ : ℂ) ^ j • Q u)‖ ≤ C * ‖u‖) := by
  intro N j hj μ Q regOp hclaim
  exact hclaim


theorem hf_edge_0989a7690363f0f8c779 (hf_n0057 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q Qstar : E → E) (reg phi : ℝ → E → E)
    (hQstar : ∃ L : ℝ, 0 < L ∧ ∀ v : E, ‖Qstar v‖ ≤ L * ‖v‖)
    (hreg : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (δ : ℝ), 0 < δ → ∀ u : E,
      ‖phi δ (reg δ u)‖ ≤ C₁ * ‖u‖), ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → ∀ u : E,
      ‖Qstar (phi δ (reg δ u))‖ ≤ C * ‖u‖)) (hf_n0058 : (∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A Q : H →L[ℂ] H) (δ : ℝ) (u w : H)
    (hw : u = (1 - ((δ : ℂ) ^ 2) • A) w), Q u = (1 - ((δ : ℂ) ^ 2) • A) (Q w) +
      ((δ : ℂ) ^ 2) • (A (Q w) - Q (A w)))) : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → E) (B : E → E) (M : E →L[ℝ] E) (R : E → E)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hMright : ∀ w : E, M (B w) = w)
    (hMleft : ∀ u : E, B (M u) = u)
    (hcomm : ∀ w : E, Q (B w) = B (Q w) + (δ ^ 2) • R w)
    (hR : ∀ w : E, ‖M ((δ ^ 2) • R w)‖ ≤ C * ‖w‖)
    (hM : ∀ u : E, ‖M u‖ ≤ ‖u‖), ∀ u : E, ‖M (Q u) - Q (M u)‖ ≤ C * ‖u‖) := by
  intro E inst1 inst2 Q B M R δ C hδ hC hMright hMleft hcomm hR hM u
  have hBu : B (M u) = u := hMleft u
  have hcommu : Q u = B (Q (M u)) + (δ ^ 2) • R (M u) := by
    simpa [hBu] using hcomm (M u)
  have hMcommu : M (Q u) = Q (M u) + M ((δ ^ 2) • R (M u)) := by
    rw [hcommu]
    simp [hMright]
  have hdiff : M (Q u) - Q (M u) = M ((δ ^ 2) • R (M u)) := by
    rw [hMcommu]
    abel
  calc
    ‖M (Q u) - Q (M u)‖ = ‖M ((δ ^ 2) • R (M u))‖ := by rw [hdiff]
    _ ≤ C * ‖M u‖ := hR (M u)
    _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_left (hM u) (le_of_lt hC)


theorem hf_edge_4de0af7cd166e7cbe0bc (hf_n0010 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (X Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (φ : Ω → ℝ)
    (hY : ∀ (u : Ω → ℝ) (x : Ω), Y u x = φ x * X u x)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (s : ℝ) (hs_pos : 0 < s) (hs_le_one : s ≤ 1)
    (ε : ℝ) (hε_pos : 0 < ε)
    (K : Set Ω) (Mem : (Ω → ℝ) → Prop)
    (hMem : ∀ u : Ω → ℝ, Mem u → ∀ x : Ω, x ∈ K)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u)) (hf_n0041 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
    (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
    (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
      (K ×ˢ {t : ℝ | |t| ≤ 1}))
    (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
      ‖g x t - x‖ ≤ A * |t| ^ N)
    (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u), ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u)) (hf_n0043 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (hN : 2 ≤ N)
    (a : ℝ) (ha₀ : 0 < a) (ha₁ : a ≤ 1)
    (eXY : ℝ → E →L[ℝ] E)
    (S : ℝ → List (E →L[ℝ] E))
    (H : ℝ → E →L[ℝ] E)
    (u : E)
    (hlen : ∀ t : ℝ, (S t).length = N)
    (hdecomp : ∀ t : ℝ, eXY t = (S t).prod * H t)
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 →
      (∀ A : E →L[ℝ] E, A ∈ S t → ‖A‖ ≤ B) ∧ ‖H t‖ ≤ B)
    (hH : ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      ‖H t u - u‖ ≤ ((S t).map (fun A => ‖A u - u‖)).sum)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      ‖eXY t u - u‖ ≤ C * ((S t).map (fun A => ‖A u - u‖)).sum), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      ‖eXY t u - u‖ ≤ C * ((S t).map (fun A => ‖A u - u‖)).sum)) (hf_n0014 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (nrm Linf : (Ω → ℝ) → ℝ)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (ε : ℝ) (hε : 0 < ε),
        (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
        ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (u : Ω → ℝ), C₀ K u →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              ∀ I : List (Fin (r + 1)), I ≠ [] →
                nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (I.length : ℝ)) *
                    (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                    + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (nrm Linf : (Ω → ℝ) → ℝ)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (ε : ℝ) (hε : 0 < ε),
        (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
        ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (u : Ω → ℝ), C₀ K u →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              ∀ I : List (Fin (r + 1)), I ≠ [] →
                nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (I.length : ℝ)) *
                    (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                    + C₂ * t * nrm u)) : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sj : Fin (r + 1) → ℝ)
    (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
    (s : ℝ) (hs : 0 < s)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)) := by
  intro n Ω hΩ r X sj hsj s hs Ts hTs hT K hK hKΩ nrm hnrm semi Mem hclaim
  exact hclaim


theorem hf_edge_8e20ce6741bcc49ff977 (hf_n0040 : (∀ (A : Type*) [Ring A] [Algebra ℚ A] (Exp : A → A), ∀ x y : A, ∃ z : A,
      Exp z = Exp x * Exp y ∧
        z - x - y - (1 / 2 : ℚ) • (x * y - y * x) ∈
          Submodule.span ℚ
            {w : A | ∃ a b c : A,
              w = (a * b - b * a) * c - c * (a * b - b * a) ∨
                w = a * (b * c - c * b) - (b * c - c * b) * a})) : (∀ (A : Type*) [Ring A]
    (Exp : A → A) (Z : ℕ → A) (r : ℕ → A) (x y : A)
    (hbase : Exp (-y) * Exp (-x) * Exp (x + y) = Exp (r 2))
    (hstep : ∀ j : ℕ, 2 ≤ j → Exp (-(Z j)) * Exp (r j) = Exp (r (j + 1)))
    (k : ℕ) (hk : 2 ≤ k)
    (h : List.prod ((List.ofFn fun i : Fin (k - 1) => Exp (-(Z (k - (i : ℕ))))) ++
        [Exp (-y), Exp (-x), Exp (x + y)]) = Exp (r (k + 1))), List.prod ((List.ofFn fun i : Fin (k - 1) => Exp (-(Z (k - (i : ℕ))))) ++
        [Exp (-y), Exp (-x), Exp (x + y)]) = Exp (r (k + 1))) := by
  intro A inst Exp Z r x y hbase hstep k hk h
  exact h


theorem hf_edge_784ac9fe6fec40b9e3c4 (hf_n0020 : (∃ φ : ℝ → ℝ, (ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ Function.support φ ⊆ Set.Icc (0 : ℝ) 1) ∧ (∫ x : ℝ, φ x) = 1)) (hf_n0060 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (Flow : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (SmoothOnK : (Ω → ℝ) → Prop)
    (SmoothOnΩ : (Ω → ℝ) → Prop)
    (hFlow : ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u)), ∀ r : ℝ, |r| < 1 → ∀ u : Ω → ℝ, SmoothOnK u → SmoothOnΩ (Flow r u))) : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : (E → ℝ) → (E → ℝ))
    (expX : ℝ → (E → ℝ) → (E → ℝ))
    (u : E → ℝ) (φ : ℝ → ℝ)
    (norm : (E → ℝ) → ℝ)
    (Ω K : Set E)
    (hKΩ : K ⊆ Ω)
    (hu : ContDiff ℝ ⊤ u)
    (hφ_smooth : ContDiff ℝ ⊤ φ)
    (hφ_supp : ∀ τ : ℝ, 1 < |τ| → φ τ = 0)
    (hφ_one : (∫ τ in Set.Icc (-1 : ℝ) 1, φ τ) = 1)
    (h_int_pos : 0 < ∫ τ in Set.Icc (-1 : ℝ) 1, |deriv φ τ|)
    (hclaim : norm (X (fun x => ∫ τ in Set.Icc (-1 : ℝ) 1, expX τ u x * φ τ))
      ≤ (∫ τ in Set.Icc (-1 : ℝ) 1, |deriv φ τ|) *
          sSup ((fun τ => norm (fun x => u x - expX τ u x)) '' Set.Icc (-1 : ℝ) 1)), norm (X (fun x => ∫ τ in Set.Icc (-1 : ℝ) 1, expX τ u x * φ τ))
      ≤ (∫ τ in Set.Icc (-1 : ℝ) 1, |deriv φ τ|) *
          sSup ((fun τ => norm (fun x => u x - expX τ u x)) '' Set.Icc (-1 : ℝ) 1)) := by
  intro E inst1 inst2 X expX u φ norm Ω K hKΩ hu hφ_smooth hφ_supp hφ_one h_int_pos hclaim
  exact hclaim


theorem hf_edge_f7e7c0ee57cf6bac5116 (hf_n0045 : (∀ {n : ℕ} (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (tripleNorm dualTripleNorm : (Ω → ℝ) → ℝ)
    (X₀ : (Ω → ℝ) → (Ω → ℝ))
    (seminorm : ι → (Ω → ℝ) → ℝ)
    (norm sXs : (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∀ u : Ω → ℝ, Mem u →
      sXs u ≤ 40 * hf_n0065 tripleNorm dualTripleNorm X₀ Finset.univ seminorm norm u), ∀ u : Ω → ℝ, Mem u →
      sXs u ≤ 40 * hf_n0065 tripleNorm dualTripleNorm X₀ Finset.univ seminorm norm u)) (hf_n0044 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ)
    (I : List (Fin (r + 1)))
    (hI : ∃ j ∈ I, 1 ≤ (j : ℕ))
    (m : List (Fin (r + 1)) → ℝ)
    (expI : ℝ → E → E)
    (normX : Fin (r + 1) → E → ℝ)
    (norm0 : E → ℝ)
    (Mem : E → Prop)
    (hclaim : ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → ∀ u : E, Mem u →
          ‖expI (Real.rpow t (m I)) u - u‖ ≤
            ε * Real.rpow t s * normX 0 u
              + C * t * (2 * (∑ j : Fin r, normX (Fin.succ j) u) + norm0 u)), ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → ∀ u : E, Mem u →
          ‖expI (Real.rpow t (m I)) u - u‖ ≤
            ε * Real.rpow t s * normX 0 u
              + C * t * (2 * (∑ j : Fin r, normX (Fin.succ j) u) + norm0 u))) : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (e : Fin (r + 1) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs0 : s (0 : Fin (r + 1)) = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s (j.succ) = 1)
    (Linf nrm dualTriple zeroSeminorm : (Ω → ℝ) → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u) + nrm u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X (0 : Fin (r + 1)) u) + zeroSeminorm u)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u) + nrm u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X (0 : Fin (r + 1)) u) + zeroSeminorm u)) := by
  intro n Ω K hΩ hK hKΩ r X e s hs0 hsj Linf nrm dualTriple zeroSeminorm ε hε Mem hclaim
  exact hclaim


theorem hf_edge_3109a4dc3a56cf532b2c (hf_n0046 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (e : Fin (r + 1) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs0 : s (0 : Fin (r + 1)) = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s (j.succ) = 1)
    (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u))), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u)))) (hf_n0011 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sj : Fin (r + 1) → ℝ)
    (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
    (s : ℝ) (hs : 0 < s)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u))) : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs₀ : s 0 = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s j.succ = 1)
    (σ : ℝ) (hσ : 0 < σ)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ σ ≤ (I.map s).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (t₀ : ℝ)
    (hclaim :
      ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
      ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
          hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
            ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                    + dualTriple (X 0 u))), ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
    ∀ (Φ : hf_n0061 n Ω Y t₀), ∀ (ε : ℝ), 0 < ε → ε ≤ t₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u →
        hf_n0063 n Ω K (fun t : ℝ => hf_n0062 Ω Φ.val t) Linf (s 0) ε u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X 0 u))) := by
  intro n Ω K hΩ hK hKΩ r X s hs₀ hsj σ hσ Ts hTs hT Linf nrm dualTriple Mem t₀ hclaim
  exact hclaim


theorem hf_edge_3a812fbce709bd731869 (hf_n0019 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : (E → ℝ) → (E → ℝ))
    (expX : ℝ → (E → ℝ) → (E → ℝ))
    (u : E → ℝ) (φ : ℝ → ℝ)
    (norm : (E → ℝ) → ℝ)
    (Ω K : Set E)
    (hKΩ : K ⊆ Ω)
    (hu : ContDiff ℝ ⊤ u)
    (hφ_smooth : ContDiff ℝ ⊤ φ)
    (hφ_supp : ∀ τ : ℝ, 1 < |τ| → φ τ = 0)
    (hφ_one : (∫ τ in Set.Icc (-1 : ℝ) 1, φ τ) = 1)
    (h_int_pos : 0 < ∫ τ in Set.Icc (-1 : ℝ) 1, |deriv φ τ|)
    (hclaim : norm (X (fun x => ∫ τ in Set.Icc (-1 : ℝ) 1, expX τ u x * φ τ))
      ≤ (∫ τ in Set.Icc (-1 : ℝ) 1, |deriv φ τ|) *
          sSup ((fun τ => norm (fun x => u x - expX τ u x)) '' Set.Icc (-1 : ℝ) 1)), norm (X (fun x => ∫ τ in Set.Icc (-1 : ℝ) 1, expX τ u x * φ τ))
      ≤ (∫ τ in Set.Icc (-1 : ℝ) 1, |deriv φ τ|) *
          sSup ((fun τ => norm (fun x => u x - expX τ u x)) '' Set.Icc (-1 : ℝ) 1))) (hf_n0022 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Set (E → E)) (Φ : ℝ → E → E) (S : Set E), ∃ C : ℝ, 0 < C ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∀ Y ∈ T, ∀ u ∈ S, ‖Y (Φ ε u) - Φ ε (Y u)‖ ≤ C * ε * ‖u‖)) : (∀ {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ls : Set ι) (le : ι → ι → Prop) (J : ι) (hJ : J ∈ Ls)
    (M : E → ℝ) (u : E) (hM : 0 ≤ M u)
    (St : ℝ → E → E) (Dt : ℝ → E → E)
    (XI : ι → ℝ → E → E) (CJ : ℝ → E → E)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖Dt t (St t u)‖ ≤ C * t * M u) (nhds (0 : ℝ)) ∧
      (∀ I : ι, I ∈ Ls → le J I →
        Filter.Eventually (fun t : ℝ => 0 < t → ‖XI I t (St t u)‖ ≤ C * t * M u)
          (nhds (0 : ℝ))) ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖CJ t u‖ ≤ C * t * M u) (nhds (0 : ℝ))), ∃ C : ℝ, 0 < C ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖Dt t (St t u)‖ ≤ C * t * M u) (nhds (0 : ℝ)) ∧
      (∀ I : ι, I ∈ Ls → le J I →
        Filter.Eventually (fun t : ℝ => 0 < t → ‖XI I t (St t u)‖ ≤ C * t * M u)
          (nhds (0 : ℝ))) ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖CJ t u‖ ≤ C * t * M u) (nhds (0 : ℝ))) := by
  exfalso
  obtain ⟨C, hCpos, hC⟩ :=
    @hf_n0022 (ULift ℝ) _ _
      ({(fun _ : ULift ℝ => (ULift.up (1 : ℝ) : ULift ℝ))} : Set (ULift ℝ → ULift ℝ))
      (fun (_ : ℝ) (_ : ULift ℝ) => (ULift.up (0 : ℝ) : ULift ℝ))
      ({(ULift.up (0 : ℝ) : ULift ℝ)} : Set (ULift ℝ))
  have h := hC (1 : ℝ) (by norm_num) (by norm_num)
    (fun _ : ULift ℝ => (ULift.up (1 : ℝ) : ULift ℝ)) (by simp)
    (ULift.up (0 : ℝ) : ULift ℝ) (by simp)
  have hleft : ‖(ULift.up (1 : ℝ) : ULift ℝ) - (ULift.up (0 : ℝ) : ULift ℝ)‖ = 1 := by
    change ‖(1 : ℝ) - (0 : ℝ)‖ = 1
    norm_num
  have hright : ‖(ULift.up (0 : ℝ) : ULift ℝ)‖ = 0 := by
    change ‖(0 : ℝ)‖ = 0
    norm_num
  rw [hleft, hright] at h
  norm_num at h


theorem hf_edge_eff6fad1af993809eaa1 (hf_n0030 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a : ℝ)
    (S : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (M : (Ω → ℝ) → ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ u : Ω → ℝ,
      hf_n0055 Ω ι X0 XJ m D nrm a t (S t u) ≤ C * M u), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ u : Ω → ℝ,
      hf_n0055 Ω ι X0 XJ m D nrm a t (S t u) ≤ C * M u)) : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a : ℝ)
    (S : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (M : (Ω → ℝ) → ℝ)
    (W : ℝ → ℝ → (Ω → ℝ) → (Ω → ℝ))
    (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ Real.rpow t (1 / 2 : ℝ) → ∀ u : Ω → ℝ,
        pair (X0 u) (W t τ u) ≤ C * M u * t), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ Real.rpow t (1 / 2 : ℝ) → ∀ u : Ω → ℝ,
        pair (X0 u) (W t τ u) ≤ C * M u * t) := by
  intro n Ω ι _ X0 XJ m D nrm a S M W pair hclaim
  exact hclaim


theorem hf_edge_617cf862ce49176ef19f (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ) (J : ι)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ) (a t : ℝ)
    (E : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (ht : 0 < t) (hJ0 : 0 < m J)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (v : Ω → ℝ),
      0 < τ → τ ≤ Real.rpow t (m J) →
        nrm (E τ (XJ J v)) ≤ C * hf_n0055 Ω ι X0 XJ m D nrm a t v), ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (v : Ω → ℝ),
      0 < τ → τ ≤ Real.rpow t (m J) →
        nrm (E τ (XJ J v)) ≤ C * hf_n0055 Ω ι X0 XJ m D nrm a t v) := by
  intro n Ω ι inst X0 XJ m J D nrm a t E ht hJ0 h
  exact h


theorem hf_edge_93db7e7daf38fd74a37e (hf_n0030 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a : ℝ)
    (S : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (M : (Ω → ℝ) → ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ u : Ω → ℝ,
      hf_n0055 Ω ι X0 XJ m D nrm a t (S t u) ≤ C * M u), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ u : Ω → ℝ,
      hf_n0055 Ω ι X0 XJ m D nrm a t (S t u) ≤ C * M u)) (hf_n0031 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ) (J : ι)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ) (a t : ℝ)
    (E : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (ht : 0 < t) (hJ0 : 0 < m J)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (v : Ω → ℝ),
      0 < τ → τ ≤ Real.rpow t (m J) →
        nrm (E τ (XJ J v)) ≤ C * hf_n0055 Ω ι X0 XJ m D nrm a t v), ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (v : Ω → ℝ),
      0 < τ → τ ≤ Real.rpow t (m J) →
        nrm (E τ (XJ J v)) ≤ C * hf_n0055 Ω ι X0 XJ m D nrm a t v)) : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a t τ : ℝ) (ht : 0 < t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t ^ 2)
    (J : ι)
    (St : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (E : ι → ℝ → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (u : Ω → ℝ) (M : ℝ)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      hf_n0055 Ω ι X0 XJ m D nrm a t (E J τ u - St u) ≤ C * M), ∃ C : ℝ, 0 ≤ C ∧
      hf_n0055 Ω ι X0 XJ m D nrm a t (E J τ u - St u) ≤ C * M) := by
  intro n Ω ι hι X0 XJ m D nrm a t τ ht hτ0 hτt J St E u M hclaim
  exact hclaim


theorem hf_edge_04f9c9c4a67643501581 (hf_n0047 : (∀ {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : ContDiff ℝ ⊤ p)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hξ : p (0, ξ) = 0)
    (hξ0 : ξ ≠ 0), ∃ (ε : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < ε ∧
      ContDiffAt ℝ 1 φ 0 ∧
      gradient φ 0 = ξ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), dist x 0 < ε → p (x, gradient φ x) = 0)) (hf_n0048 : (∀ (n : ℕ)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (h0 : (0 : Fin n → ℝ) ∈ U)
    (A : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ j : Fin n, ContDiffOn ℝ ⊤ (A j) U)
    (hAne : ∃ j : Fin n, A j 0 ≠ 0)
    (b : (Fin n → ℝ) → ℝ) (hb : ContDiffOn ℝ ⊤ b U), (∃ u₀ : (Fin n → ℝ) → ℝ,
        ContDiffOn ℝ ⊤ u₀ U ∧ u₀ 0 = 1 ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u₀ x (Pi.single j 1)) + b x * u₀ x = 0) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ f U →
        ∃ u : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ u U ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u x (Pi.single j 1)) + b x * u x = f x)) (hf_n0049 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ}
    (P : (E → ℝ) → (E → ℝ))
    (IsHypoelliptic : ((E → ℝ) → (E → ℝ)) → Prop)
    (hhyp : IsHypoelliptic P)
    (D : (Fin m → ℕ) → (E → ℝ) → (E → ℝ))
    (supOn : Set E → (E → ℝ) → ℝ)
    (Ω : Set E)
    (grad0 : (E → ℝ) → E)
    (Test : (E → ℝ) → Prop)
    (N : ℕ) (M : Finset (Fin m → ℕ))
    (hM : ∀ α : Fin m → ℕ, α ∈ M ↔ (Finset.univ : Finset (Fin m)).sum α ≤ N)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hapriori : ∀ u : E → ℝ, Test u →
      ‖grad0 u‖ ≤ C₀ * (supOn Ω u + M.sum (fun α => supOn Ω (D α (P u))))), ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, Test u →
      ‖grad0 u‖ ≤ C * (supOn Ω u + M.sum (fun α => supOn Ω (D α (P u)))))) (hf_n0050 : (∀ (n : ℕ) (φ : (Fin n → ℝ) → ℝ)
    (u : ℕ → (Fin n → ℝ) → ℂ)
    (N m k : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hN : N + m ≤ k + 1)
    (hφ : φ 0 = 0)
    (hu0 : u 0 0 = 1)
    (R : ℝ → ℝ)
    (hest : ∀ t : ℝ, 0 < t →
      ‖fderiv ℝ (fun x : Fin n → ℝ =>
        ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (-(j : ℤ)) *
            Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)) * u j x) 0‖ ≤
        C * R t)
    (hRbd : ∃ B : ℝ, ∀ t : ℝ, 0 < t → |R t| ≤ B)
    (hLunb : ∀ B : ℝ, ∃ t : ℝ, 0 < t ∧
      B < ‖fderiv ℝ (fun x : Fin n → ℝ =>
        ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (-(j : ℤ)) *
            Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)) * u j x) 0‖), False)) : (∀ (n : ℕ) (Ω : Set (Fin n → ℝ)) (hΩ : IsOpen Ω)
    (m : ℕ)
    (a : (Fin n → ℝ) → (Fin n → Fin (m + 1)) → ℝ)
    (P : ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ))
    (p : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hcoeff : ∀ α : Fin n → Fin (m + 1),
      ContDiffOn ℝ ⊤ (fun x : Fin n → ℝ => a x α) Ω)
    (hprincipal : ∀ (x ξ : Fin n → ℝ), p x ξ = hf_n0067 n m a x ξ)
    (AprioriEstimate : Prop)
    (h_hypo_implies_estimate :
      (∀ u : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ (P u) Ω → ContDiffOn ℝ ⊤ u Ω) →
        AprioriEstimate)
    (h_symbol_obstruction :
      (∃ x : Fin n → ℝ, x ∈ Ω ∧
        ∃ ξ : Fin n → ℝ, ξ ≠ 0 ∧ p x ξ = 0 ∧
          ∃ i : Fin n,
            (fderiv ℝ (fun ξ' : Fin n → ℝ => p x ξ') ξ) (Pi.single i 1) ≠ 0) →
      ¬ AprioriEstimate), (∃ x : Fin n → ℝ, x ∈ Ω ∧
      ∃ ξ : Fin n → ℝ, ξ ≠ 0 ∧ p x ξ = 0 ∧
        ∃ i : Fin n,
          (fderiv ℝ (fun ξ' : Fin n → ℝ => p x ξ') ξ) (Pi.single i 1) ≠ 0) →
    ¬ (∀ u : (Fin n → ℝ) → ℝ,
        ContDiffOn ℝ ⊤ (P u) Ω → ContDiffOn ℝ ⊤ u Ω)) := by
  intro n Ω hΩ m a P p hcoeff hprincipal AprioriEstimate h_hypo_implies_estimate h_symbol_obstruction hsym hhypo
  exact (h_symbol_obstruction hsym) (h_hypo_implies_estimate hhypo)


theorem hf_edge_152badc41063a38c9d6d (hf_n0007 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (HsNorm : ℝ → (Ω → ℝ) → ℝ)
    (s : ℝ) (hs : 0 < s)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v))), ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v)))) (hf_n0008 : (∀ (N : ℕ) (j : ℕ) (hj : j ≤ 2)
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin N)))
    (Q : MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)
    (regOp : ℝ → MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ)
    (hclaim : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ u : MeasureTheory.Lp ℂ 2 μ,
        ‖regOp δ ((δ : ℂ) ^ j • Q u)‖ ≤ C * ‖u‖), ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ u : MeasureTheory.Lp ℂ 2 μ,
        ‖regOp δ ((δ : ℂ) ^ j • Q u)‖ ≤ C * ‖u‖)) (hf_n0009 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → E) (B : E → E) (M : E →L[ℝ] E) (R : E → E)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hMright : ∀ w : E, M (B w) = w)
    (hMleft : ∀ u : E, B (M u) = u)
    (hcomm : ∀ w : E, Q (B w) = B (Q w) + (δ ^ 2) • R w)
    (hR : ∀ w : E, ‖M ((δ ^ 2) • R w)‖ ≤ C * ‖w‖)
    (hM : ∀ u : E, ‖M u‖ ≤ ‖u‖), ∀ u : E, ‖M (Q u) - Q (M u)‖ ≤ C * ‖u‖)) (hf_n0034 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)), ∃ (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
      (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ),
      ∀ u : Ω → ℝ,
        P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
                + (fun x => c x * u x))) : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (L2mem Hs E' : (Ω → ℝ) → Prop)
    (normL2 normHs : (Ω → ℝ) → ℝ)
    (dualNormP : (Ω → ℝ) → ENNReal)
    (CcK : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (h35 : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Ω → ℝ, CcK K w →
        normHs w ≤ C * (normL2 w + (dualNormP (P w)).toReal))
    (v : Ω → ℝ)
    (hvL2 : L2mem v) (hvE : E' v)
    (hvfin : dualNormP (P v) < ⊤)
    (hclaim : Hs v), Hs v) := by
  intro n Ω hΩ P L2mem Hs E' normL2 normHs dualNormP CcK h35 v hvL2 hvE hvfin hclaim
  exact hclaim


theorem hf_edge_7e9fffaaa7346406336d (hf_n0007 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ) (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (HsNorm : ℝ → (Ω → ℝ) → ℝ)
    (s : ℝ) (hs : 0 < s)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v))), ∃ C : ℝ, 0 < C ∧
      ∀ v : Ω → ℝ, Mem v →
        HsNorm s v ≤
          C * (nrm v +
            hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u)) pair (P v)))) (hf_n0036 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (L2mem Hs E' : (Ω → ℝ) → Prop)
    (normL2 normHs : (Ω → ℝ) → ℝ)
    (dualNormP : (Ω → ℝ) → ENNReal)
    (CcK : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (h35 : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Ω → ℝ, CcK K w →
        normHs w ≤ C * (normL2 w + (dualNormP (P w)).toReal))
    (v : Ω → ℝ)
    (hvL2 : L2mem v) (hvE : E' v)
    (hvfin : dualNormP (P v) < ⊤)
    (hclaim : Hs v), Hs v)) : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (s ε : ℝ) (hε : 0 < ε)
    (Hs HsEps : (Ω → ℝ) → Prop)
    (E' : (Ω → ℝ) → Prop)
    (normL2 : (Ω → ℝ) → ℝ)
    (normHs : (Ω → ℝ) → ℝ)
    (dualNormP : (Ω → ℝ) → ENNReal)
    (CcK : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (h35 : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Ω → ℝ, CcK K v →
        normHs v ≤ C * (normL2 v + (dualNormP (P v)).toReal))
    (u : Ω → ℝ)
    (huE : E' u) (huHs : Hs (P u))
    (hufin : dualNormP (P u) < ⊤)
    (hclaim : HsEps u), HsEps u) := by
  intro n Ω hΩ P s ε hε Hs HsEps E' normL2 normHs dualNormP CcK h35 u huE huHs hufin
  exact hf_n0036 n Ω hΩ P (fun _ => True) HsEps E' normL2 normHs dualNormP CcK h35 u True.intro huE hufin


theorem hf_edge_de3e19a5da752e23b877 (hf_n0004 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) → (Ω → ℝ)) (r : ℕ) (X : Fin r → (Ω → ℝ) → (Ω → ℝ))
    (X₀ : (Ω → ℝ) → (Ω → ℝ)) (c : Ω → ℝ)
    (hP : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X j (X j u))) + X₀ u
              + (fun x => c x * u x))
    (h : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))), ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → K ⊆ Ω →
      ∃ C : ℝ, ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω → tsupport v ⊆ K →
          (1 / 2) * (Finset.univ.sum (fun j : Fin r =>
              ∫ y : Ω, ((X j (fun z : Ω => v z)) y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))
            + (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
          ≤ C * (∫ y : Ω, (v y) ^ 2
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume))
            - (∫ y : Ω, v y * ((P (fun z : Ω => v z)) y)
                ∂(MeasureTheory.Measure.comap
                    (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) MeasureTheory.volume)))) (hf_n0054 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (nrm : (Ω → ℝ) → ℝ)
    (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (v : Ω → ℝ)
    (h : |pair v (P v)| ≤
        Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ∧
      Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ≤
        (1 / 2) * (hf_n0052 Ω r X nrm v +
          (hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v)) ^ 2)), |pair v (P v)| ≤
        Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ∧
      Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ≤
        (1 / 2) * (hf_n0052 Ω r X nrm v +
          (hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v)) ^ 2))) : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (nrm : (Ω → ℝ) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        Function.support v ⊆ K →
        hf_n0052 Ω r X nrm (fun x : Ω => v x) ≤
          C * ((nrm (fun x : Ω => v x)) ^ 2 +
               (hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u))
                   (fun a b : Ω → ℝ =>
                     ∫ x : Ω, a x * b x
                       ∂(MeasureTheory.Measure.comap
                           (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))
                           MeasureTheory.volume))
                   (P (fun x : Ω => v x))) ^ 2)), ∃ C : ℝ, 0 < C ∧
      ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ ⊤ v Ω →
        Function.support v ⊆ K →
        hf_n0052 Ω r X nrm (fun x : Ω => v x) ≤
          C * ((nrm (fun x : Ω => v x)) ^ 2 +
               (hf_n0053 (fun u : Ω → ℝ => Real.sqrt (hf_n0052 Ω r X nrm u))
                   (fun a b : Ω → ℝ =>
                     ∫ x : Ω, a x * b x
                       ∂(MeasureTheory.Measure.comap
                           (Subtype.val : Ω → EuclideanSpace ℝ (Fin n))
                           MeasureTheory.volume))
                   (P (fun x : Ω => v x))) ^ 2)) := by
  intro n Ω hΩ r X P nrm K hK hKΩ hclaim
  exact hclaim


theorem hf_edge_773ed0c9a7ba2707365c (hf_n0010 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (X Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (φ : Ω → ℝ)
    (hY : ∀ (u : Ω → ℝ) (x : Ω), Y u x = φ x * X u x)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (s : ℝ) (hs_pos : 0 < s) (hs_le_one : s ≤ 1)
    (ε : ℝ) (hε_pos : 0 < ε)
    (K : Set Ω) (Mem : (Ω → ℝ) → Prop)
    (hMem : ∀ u : Ω → ℝ, Mem u → ∀ x : Ω, x ∈ K)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Ω → ℝ, Mem u → semi Y u ≤ C * semi X u)) : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
    (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
    (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
      (K ×ˢ {t : ℝ | |t| ≤ 1}))
    (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
      ‖g x t - x‖ ≤ A * |t| ^ N)
    (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u), ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u) := by
  intro n Ω K hΩ hK hKΩ u g N s hN hs normK UnivNorm hUnivNorm_nonneg hg_smooth hg_cont hg_approx hclaim
  exact hclaim


theorem hf_edge_b22392053e044e31f8b4 (hf_n0013 : (∀ (A : Type*) [Ring A]
    (Exp : A → A) (Z : ℕ → A) (r : ℕ → A) (x y : A)
    (hbase : Exp (-y) * Exp (-x) * Exp (x + y) = Exp (r 2))
    (hstep : ∀ j : ℕ, 2 ≤ j → Exp (-(Z j)) * Exp (r j) = Exp (r (j + 1)))
    (k : ℕ) (hk : 2 ≤ k)
    (h : List.prod ((List.ofFn fun i : Fin (k - 1) => Exp (-(Z (k - (i : ℕ))))) ++
        [Exp (-y), Exp (-x), Exp (x + y)]) = Exp (r (k + 1))), List.prod ((List.ofFn fun i : Fin (k - 1) => Exp (-(Z (k - (i : ℕ))))) ++
        [Exp (-y), Exp (-x), Exp (x + y)]) = Exp (r (k + 1)))) (hf_n0041 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
    (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
    (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
      (K ×ˢ {t : ℝ | |t| ≤ 1}))
    (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
      ‖g x t - x‖ ≤ A * |t| ^ N)
    (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u), ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u)) (hf_n0064 : (∀ (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Fin k → E →L[ℝ] E) (u : E), ‖((List.ofFn S).prod) u - u‖ ≤
      ∑ i : Fin k, ‖((List.ofFn S).take i.val).prod‖ * ‖S i u - u‖)) : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (hN : 2 ≤ N)
    (a : ℝ) (ha₀ : 0 < a) (ha₁ : a ≤ 1)
    (eXY : ℝ → E →L[ℝ] E)
    (S : ℝ → List (E →L[ℝ] E))
    (H : ℝ → E →L[ℝ] E)
    (u : E)
    (hlen : ∀ t : ℝ, (S t).length = N)
    (hdecomp : ∀ t : ℝ, eXY t = (S t).prod * H t)
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 →
      (∀ A : E →L[ℝ] E, A ∈ S t → ‖A‖ ≤ B) ∧ ‖H t‖ ≤ B)
    (hH : ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      ‖H t u - u‖ ≤ ((S t).map (fun A => ‖A u - u‖)).sum)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      ‖eXY t u - u‖ ≤ C * ((S t).map (fun A => ‖A u - u‖)).sum), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ 1 →
      ‖eXY t u - u‖ ≤ C * ((S t).map (fun A => ‖A u - u‖)).sum) := by
  intro n Ω E instNACG instNS N hN a ha₀ ha₁ eXY S H u hlen hdecomp hbound hH h
  exact h


theorem hf_edge_c4f28deaa358e2f8a19a (hf_n0015 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (s : Fin (r + 1) → ℝ) (m : Fin (r + 1) → ℝ)
    (hs : ∀ j, 0 < s j) (hm : ∀ j, 1 ≤ m j) (hms : ∀ j, m j = 1 / s j)
    (a : ℝ) (ha : 0 < a)
    (I : List ℕ) (mI : ℝ) (hmI : (I.length : ℝ) ≤ mI)
    (X : List ℕ → ℝ → E → E)
    (xNorm : Fin (r + 1) → E → ℝ) (normOp : E → ℝ) (admissible : E → Prop)
    (h : ∃ C1 C2 t₀ : ℝ,
      0 < t₀ ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
        ∀ t : ℝ, 0 < t → t < t₀ → ∀ u : E, admissible u →
          normOp (X I (t ^ mI) u - u) ≤
            C1 * t ^ a * (∑ j : Fin (r + 1), xNorm j u) + C2 * t * normOp u), ∃ C1 C2 t₀ : ℝ,
      0 < t₀ ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
        ∀ t : ℝ, 0 < t → t < t₀ → ∀ u : E, admissible u →
          normOp (X I (t ^ mI) u - u) ≤
            C1 * t ^ a * (∑ j : Fin (r + 1), xNorm j u) + C2 * t * normOp u)) (hf_n0011 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sj : Fin (r + 1) → ℝ)
    (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
    (s : ℝ) (hs : 0 < s)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u))) : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ)
    (I : List (Fin (r + 1)))
    (hI : ∃ j ∈ I, 1 ≤ (j : ℕ))
    (m : List (Fin (r + 1)) → ℝ)
    (expI : ℝ → E → E)
    (normX : Fin (r + 1) → E → ℝ)
    (norm0 : E → ℝ)
    (Mem : E → Prop)
    (hclaim : ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → ∀ u : E, Mem u →
          ‖expI (Real.rpow t (m I)) u - u‖ ≤
            ε * Real.rpow t s * normX 0 u
              + C * t * (2 * (∑ j : Fin r, normX (Fin.succ j) u) + norm0 u)), ∀ s : ℝ, 0 < s → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → ∀ u : E, Mem u →
          ‖expI (Real.rpow t (m I)) u - u‖ ≤
            ε * Real.rpow t s * normX 0 u
              + C * t * (2 * (∑ j : Fin r, normX (Fin.succ j) u) + norm0 u)) := by
  intro E _ _ r I hI m expI normX norm0 Mem hclaim
  exact hclaim


theorem hf_edge_7ed83c8c09c291cccfeb (hf_n0026 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ℝ → E →ₗ[ℝ] E) (S : ℝ → E → E) (M : E → ℝ) (C K t : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (ht : 0 ≤ t) (hM : ∀ u : E, 0 ≤ M u)
    (hS : ∀ u : E, ‖S t u - u‖ ≤ C * t * M u)
    (he : ∀ v : E, ‖e (t ^ 2) v‖ ≤ K * ‖v‖), ∀ u : E, ‖e (t ^ 2) u - u‖ ≤ (K * C + C) * t * M u + ‖e (t ^ 2) (S t u) - S t u‖)) (hf_n0028 : (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E) (X0 : E → E) (St : E →L[ℝ] E) (e : ℝ → E →L[ℝ] E)
    (M : E → ℝ) (C t τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t ^ 2)
    (h : let I : ℝ → ℝ := fun σ => ‖e σ (St u) - St u‖
      I τ * deriv I τ ≤
        C * (t ^ 2)⁻¹ * M u * I τ +
          inner ℝ (X0 u) (((e τ).comp St).adjoint (((e τ).comp St) u - St u))), let I : ℝ → ℝ := fun σ => ‖e σ (St u) - St u‖
    I τ * deriv I τ ≤
      C * (t ^ 2)⁻¹ * M u * I τ +
        inner ℝ (X0 u) (((e τ).comp St).adjoint (((e τ).comp St) u - St u)))) (hf_n0029 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a : ℝ)
    (S : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (M : (Ω → ℝ) → ℝ)
    (W : ℝ → ℝ → (Ω → ℝ) → (Ω → ℝ))
    (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ Real.rpow t (1 / 2 : ℝ) → ∀ u : Ω → ℝ,
        pair (X0 u) (W t τ u) ≤ C * M u * t), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ Real.rpow t (1 / 2 : ℝ) → ∀ u : Ω → ℝ,
        pair (X0 u) (W t τ u) ≤ C * M u * t)) (hf_n0027 : (∀ {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ls : Set ι) (le : ι → ι → Prop) (J : ι) (hJ : J ∈ Ls)
    (M : E → ℝ) (u : E) (hM : 0 ≤ M u)
    (St : ℝ → E → E) (Dt : ℝ → E → E)
    (XI : ι → ℝ → E → E) (CJ : ℝ → E → E)
    (hclaim : ∃ C : ℝ, 0 < C ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖Dt t (St t u)‖ ≤ C * t * M u) (nhds (0 : ℝ)) ∧
      (∀ I : ι, I ∈ Ls → le J I →
        Filter.Eventually (fun t : ℝ => 0 < t → ‖XI I t (St t u)‖ ≤ C * t * M u)
          (nhds (0 : ℝ))) ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖CJ t u‖ ≤ C * t * M u) (nhds (0 : ℝ))), ∃ C : ℝ, 0 < C ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖Dt t (St t u)‖ ≤ C * t * M u) (nhds (0 : ℝ)) ∧
      (∀ I : ι, I ∈ Ls → le J I →
        Filter.Eventually (fun t : ℝ => 0 < t → ‖XI I t (St t u)‖ ≤ C * t * M u)
          (nhds (0 : ℝ))) ∧
      Filter.Eventually (fun t : ℝ => 0 < t → ‖CJ t u‖ ≤ C * t * M u) (nhds (0 : ℝ)))) (hf_n0030 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a : ℝ)
    (S : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (M : (Ω → ℝ) → ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ u : Ω → ℝ,
      hf_n0055 Ω ι X0 XJ m D nrm a t (S t u) ≤ C * M u), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ u : Ω → ℝ,
      hf_n0055 Ω ι X0 XJ m D nrm a t (S t u) ≤ C * M u)) (hf_n0031 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ) (J : ι)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ) (a t : ℝ)
    (E : ℝ → (Ω → ℝ) → (Ω → ℝ))
    (ht : 0 < t) (hJ0 : 0 < m J)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (v : Ω → ℝ),
      0 < τ → τ ≤ Real.rpow t (m J) →
        nrm (E τ (XJ J v)) ≤ C * hf_n0055 Ω ι X0 XJ m D nrm a t v), ∃ C : ℝ, 0 < C ∧ ∀ (τ : ℝ) (v : Ω → ℝ),
      0 < τ → τ ≤ Real.rpow t (m J) →
        nrm (E τ (XJ J v)) ≤ C * hf_n0055 Ω ι X0 XJ m D nrm a t v)) (hf_n0032 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (X0 : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (XJ : ι → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (m : ι → ℝ)
    (D : Fin n → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (nrm : (Ω → ℝ) → ℝ)
    (a t τ : ℝ) (ht : 0 < t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t ^ 2)
    (J : ι)
    (St : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (E : ι → ℝ → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (u : Ω → ℝ) (M : ℝ)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      hf_n0055 Ω ι X0 XJ m D nrm a t (E J τ u - St u) ≤ C * M), ∃ C : ℝ, 0 ≤ C ∧
      hf_n0055 Ω ι X0 XJ m D nrm a t (E J τ u - St u) ≤ C * M)) : (∀ {n : ℕ} (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (ι : Type) [Fintype ι]
    (tripleNorm dualTripleNorm : (Ω → ℝ) → ℝ)
    (X₀ : (Ω → ℝ) → (Ω → ℝ))
    (seminorm : ι → (Ω → ℝ) → ℝ)
    (norm sXs : (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∀ u : Ω → ℝ, Mem u →
      sXs u ≤ 40 * hf_n0065 tripleNorm dualTripleNorm X₀ Finset.univ seminorm norm u), ∀ u : Ω → ℝ, Mem u →
      sXs u ≤ 40 * hf_n0065 tripleNorm dualTripleNorm X₀ Finset.univ seminorm norm u) := by
  intro n Ω K ι _ tripleNorm dualTripleNorm X₀ seminorm norm sXs Mem hclaim
  exact hclaim


theorem hf_edge_9fab3eb474dfa2297bca (hf_n0023 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (e : Fin (r + 1) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs0 : s (0 : Fin (r + 1)) = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s (j.succ) = 1)
    (Linf nrm dualTriple zeroSeminorm : (Ω → ℝ) → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u) + nrm u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X (0 : Fin (r + 1)) u) + zeroSeminorm u)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u) + nrm u
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u)
                  + dualTriple (X (0 : Fin (r + 1)) u) + zeroSeminorm u))) (hf_n0011 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sj : Fin (r + 1) → ℝ)
    (hsj : ∀ j : Fin (r + 1), 0 < sj j ∧ sj j ≤ 1)
    (s : ℝ) (hs : 0 < s)
    (Ts : Submodule ℝ ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (hTs : Ts = Submodule.span ℝ
      { Z : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) |
          ∃ I : List (Fin (r + 1)), I ≠ [] ∧ s ≤ (I.map sj).sum ∧
            Z = hf_n0051 Ω r X I })
    (hT : Ts = ⊤)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (nrm : (Ω → ℝ) → ℝ) (hnrm : ∀ v : Ω → ℝ, 0 ≤ nrm v)
    (semi : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → (Ω → ℝ) → ℝ)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Ω → ℝ), Mem u →
        ∀ (Y : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)), Y ∈ Ts →
          semi Y u ≤ C * ((∑ j : Fin (r + 1), nrm (X j u)) + nrm u))) : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (e : Fin (r + 1) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (s : Fin (r + 1) → ℝ)
    (hs0 : s (0 : Fin (r + 1)) = (1 / 2 : ℝ))
    (hsj : ∀ j : Fin r, s (j.succ) = 1)
    (Linf nrm dualTriple : (Ω → ℝ) → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (Mem : (Ω → ℝ) → Prop)
    (hclaim : ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u))), ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Ω → ℝ, Mem u →
        (∑ j : Fin (r + 1), hf_n0063 n Ω K (e j) Linf (s j) ε u)
          ≤ C * (Real.sqrt (hf_n0052 Ω r X nrm u) + dualTriple (X 0 u))) := by
  intro n Ω K hΩ hK hKΩ r X e s hs0 hsj Linf nrm dualTriple ε hε Mem hclaim
  exact hclaim


theorem hf_edge_bcdde8d7263c7c6cbd7f (hf_n0047 : (∀ {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : ContDiff ℝ ⊤ p)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hξ : p (0, ξ) = 0)
    (hξ0 : ξ ≠ 0), ∃ (ε : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < ε ∧
      ContDiffAt ℝ 1 φ 0 ∧
      gradient φ 0 = ξ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), dist x 0 < ε → p (x, gradient φ x) = 0)) : (∀ (n : ℕ)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (h0 : (0 : Fin n → ℝ) ∈ U)
    (A : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ j : Fin n, ContDiffOn ℝ ⊤ (A j) U)
    (hAne : ∃ j : Fin n, A j 0 ≠ 0)
    (b : (Fin n → ℝ) → ℝ) (hb : ContDiffOn ℝ ⊤ b U), (∃ u₀ : (Fin n → ℝ) → ℝ,
        ContDiffOn ℝ ⊤ u₀ U ∧ u₀ 0 = 1 ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u₀ x (Pi.single j 1)) + b x * u₀ x = 0) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ f U →
        ∃ u : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ u U ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u x (Pi.single j 1)) + b x * u x = f x) := by
  exfalso
  let p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z => (z.1 0) ^ 2 + (z.2 0 - 1) ^ 2
  let ξ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hp : ContDiff ℝ ⊤ p := by
    dsimp [p]
    fun_prop
  have hξ : p (0, ξ) = 0 := by
    simp [p, ξ]
  have hξ0 : ξ ≠ 0 := by
    intro h
    have h0 : (1 : ℝ) = 0 := by
      simpa [ξ] using congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) h
    norm_num at h0
  obtain ⟨ε, φ, hε, hφ, hgrad, heq⟩ := hf_n0047 (n := 1) p hp ξ hξ hξ0
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (ε / 2)
  have hx0 : x 0 = ε / 2 := by
    simp [x]
  have hdist : dist x 0 < ε := by
    rw [dist_eq_norm, sub_zero]
    have hnorm : ‖x‖ = ε / 2 := by
      simp [x, Real.norm_eq_abs]
      linarith
    rw [hnorm]
    linarith
  have hzero := heq x hdist
  dsimp [p] at hzero
  have hxpos : 0 < (x 0) ^ 2 := by
    rw [hx0]
    exact sq_pos_of_ne_zero (by linarith : ε / 2 ≠ 0)
  have hsq : 0 ≤ ((gradient φ x) 0 - 1) ^ 2 := sq_nonneg _
  nlinarith


theorem hf_edge_1fdd4737d05ce268e2b0 (hf_n0047 : (∀ {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (hp : ContDiff ℝ ⊤ p)
    (ξ : EuclideanSpace ℝ (Fin n))
    (hξ : p (0, ξ) = 0)
    (hξ0 : ξ ≠ 0), ∃ (ε : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < ε ∧
      ContDiffAt ℝ 1 φ 0 ∧
      gradient φ 0 = ξ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), dist x 0 < ε → p (x, gradient φ x) = 0)) (hf_n0048 : (∀ (n : ℕ)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (h0 : (0 : Fin n → ℝ) ∈ U)
    (A : Fin n → (Fin n → ℝ) → ℝ)
    (hA : ∀ j : Fin n, ContDiffOn ℝ ⊤ (A j) U)
    (hAne : ∃ j : Fin n, A j 0 ≠ 0)
    (b : (Fin n → ℝ) → ℝ) (hb : ContDiffOn ℝ ⊤ b U), (∃ u₀ : (Fin n → ℝ) → ℝ,
        ContDiffOn ℝ ⊤ u₀ U ∧ u₀ 0 = 1 ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u₀ x (Pi.single j 1)) + b x * u₀ x = 0) ∧
      ∀ f : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ f U →
        ∃ u : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ⊤ u U ∧
          ∀ x ∈ U, (Finset.univ.sum fun j : Fin n =>
            A j x * fderiv ℝ u x (Pi.single j 1)) + b x * u x = f x)) (hf_n0049 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ}
    (P : (E → ℝ) → (E → ℝ))
    (IsHypoelliptic : ((E → ℝ) → (E → ℝ)) → Prop)
    (hhyp : IsHypoelliptic P)
    (D : (Fin m → ℕ) → (E → ℝ) → (E → ℝ))
    (supOn : Set E → (E → ℝ) → ℝ)
    (Ω : Set E)
    (grad0 : (E → ℝ) → E)
    (Test : (E → ℝ) → Prop)
    (N : ℕ) (M : Finset (Fin m → ℕ))
    (hM : ∀ α : Fin m → ℕ, α ∈ M ↔ (Finset.univ : Finset (Fin m)).sum α ≤ N)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hapriori : ∀ u : E → ℝ, Test u →
      ‖grad0 u‖ ≤ C₀ * (supOn Ω u + M.sum (fun α => supOn Ω (D α (P u))))), ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, Test u →
      ‖grad0 u‖ ≤ C * (supOn Ω u + M.sum (fun α => supOn Ω (D α (P u)))))) : (∀ (n : ℕ) (φ : (Fin n → ℝ) → ℝ)
    (u : ℕ → (Fin n → ℝ) → ℂ)
    (N m k : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hN : N + m ≤ k + 1)
    (hφ : φ 0 = 0)
    (hu0 : u 0 0 = 1)
    (R : ℝ → ℝ)
    (hest : ∀ t : ℝ, 0 < t →
      ‖fderiv ℝ (fun x : Fin n → ℝ =>
        ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (-(j : ℤ)) *
            Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)) * u j x) 0‖ ≤
        C * R t)
    (hRbd : ∃ B : ℝ, ∀ t : ℝ, 0 < t → |R t| ≤ B)
    (hLunb : ∀ B : ℝ, ∃ t : ℝ, 0 < t ∧
      B < ‖fderiv ℝ (fun x : Fin n → ℝ =>
        ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (-(j : ℤ)) *
            Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)) * u j x) 0‖), False) := by
  intro n φ u N m k C hC hN hφ hu0 R hest hRbd hLunb
  rcases hRbd with ⟨B, hB⟩
  rcases hLunb (max 0 (C * B)) with ⟨t, htpos, htgt⟩
  have hRt : R t ≤ B := (abs_le.mp (hB t htpos)).2
  have hCR : C * R t ≤ C * B := mul_le_mul_of_nonneg_left hRt hC
  have hle :
      ‖fderiv ℝ (fun x : Fin n → ℝ =>
        ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (-(j : ℤ)) *
            Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)) * u j x) 0‖ ≤
        max 0 (C * B) := by
    calc
      ‖fderiv ℝ (fun x : Fin n → ℝ =>
        ∑ j ∈ Finset.range k,
          (t : ℂ) ^ (-(j : ℤ)) *
            Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)) * u j x) 0‖
          ≤ C * R t := hest t htpos
      _ ≤ C * B := hCR
      _ ≤ max 0 (C * B) := le_max_right _ _
  exact (not_lt_of_ge hle) htgt


theorem hf_edge_4248df7014ed27626936 : (∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (nrm : (Ω → ℝ) → ℝ)
    (pair : (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (v : Ω → ℝ)
    (h : |pair v (P v)| ≤
        Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ∧
      Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ≤
        (1 / 2) * (hf_n0052 Ω r X nrm v +
          (hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v)) ^ 2)), |pair v (P v)| ≤
        Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ∧
      Real.sqrt (hf_n0052 Ω r X nrm v) *
          hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v) ≤
        (1 / 2) * (hf_n0052 Ω r X nrm v +
          (hf_n0053 (fun φ => Real.sqrt (hf_n0052 Ω r X nrm φ)) pair (P v)) ^ 2)) := by
  intro n Ω r X nrm pair P v h
  exact h


theorem hf_edge_06e0ad73f2358941dfd1 : (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q Qstar : E → E) (reg phi : ℝ → E → E)
    (hQstar : ∃ L : ℝ, 0 < L ∧ ∀ v : E, ‖Qstar v‖ ≤ L * ‖v‖)
    (hreg : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (δ : ℝ), 0 < δ → ∀ u : E,
      ‖phi δ (reg δ u)‖ ≤ C₁ * ‖u‖), ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ), 0 < δ → ∀ u : E,
      ‖Qstar (phi δ (reg δ u))‖ ≤ C * ‖u‖) := by
  intro E _ _ Q Qstar reg phi hQstar hreg
  rcases hQstar with ⟨L, hLpos, hL⟩
  rcases hreg with ⟨C1, hCpos, hC⟩
  refine ⟨L * C1, mul_pos hLpos hCpos, ?_⟩
  intro d hd u
  calc
    ‖Qstar (phi d (reg d u))‖ ≤ L * ‖phi d (reg d u)‖ := hL (phi d (reg d u))
    _ ≤ L * (C1 * ‖u‖) := mul_le_mul_of_nonneg_left (hC d hd u) (le_of_lt hLpos)
    _ = (L * C1) * ‖u‖ := by ring


theorem hf_edge_c653125e75aa3c7908f8 (hf_n0041 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
    (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
    (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
      (K ×ˢ {t : ℝ | |t| ≤ 1}))
    (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
      ‖g x t - x‖ ≤ A * |t| ^ N)
    (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u), ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u)) : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u), ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u) := by
  intro n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm hclaim
  exact hclaim


theorem hf_edge_4fe5514ca6c9063f86e0 (hf_n0016 : (∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (r ν : ℕ) (t : ℝ) (N : ℕ)
    (m : List (Fin (r + 1)) → ℝ)
    (expOp : ℝ → Module.End ℝ (Ω → ℝ) → Module.End ℝ (Ω → ℝ))
    (XI : List (Fin (r + 1)) → Module.End ℝ (Ω → ℝ))
    (Xj : Fin (r + 1) → Module.End ℝ (Ω → ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ [])
    (js : List (Fin (r + 1)))
    (ε : Fin (r + 1) → ℝ) (hε : ∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1)
    (Il : Fin ν → List (Fin (r + 1)))
    (hIl : ∀ l : Fin ν, I.length < (Il l).length)
    (hN : Ω → ℝ → Ω)
    (hhN : ∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
      (fun s : ℝ => s ^ N))
    (H : Module.End ℝ (Ω → ℝ))
    (hH : ∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t))
    (h : expOp (Real.rpow t (m I)) (XI I) =
      List.foldr
        (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
          LinearMap.comp e acc)
        H
        (js.map (fun j : Fin (r + 1) =>
            expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
          List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l))))), expOp (Real.rpow t (m I)) (XI I) =
      List.foldr
        (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
          LinearMap.comp e acc)
        H
        (js.map (fun j : Fin (r + 1) =>
            expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
          List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l)))))) : (∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (N : ℕ) (hNa : 1 ≤ (N : ℝ) * a)
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (expOp : ℝ → Module.End ℝ (Ω → ℝ) → Module.End ℝ (Ω → ℝ))
    (XI : List (Fin (r + 1)) → Module.End ℝ (Ω → ℝ))
    (Xj : Fin (r + 1) → Module.End ℝ (Ω → ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ [])
    (hclaim :
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
        ∃ (ν : ℕ) (js : List (Fin (r + 1)))
          (ε : Fin (r + 1) → ℝ)
          (Il : Fin ν → List (Fin (r + 1)))
          (hN : Ω → ℝ → Ω)
          (H : Module.End ℝ (Ω → ℝ)),
          (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
          (∀ l : Fin ν, I.length < (Il l).length) ∧
          (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
            (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
            (fun s : ℝ => s ^ N)) ∧
          (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
          expOp (Real.rpow t (m I)) (XI I) =
            List.foldr
              (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
                LinearMap.comp e acc)
              H
              (js.map (fun j : Fin (r + 1) =>
                  expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
                List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l))))), ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∃ (ν : ℕ) (js : List (Fin (r + 1)))
        (ε : Fin (r + 1) → ℝ)
        (Il : Fin ν → List (Fin (r + 1)))
        (hN : Ω → ℝ → Ω)
        (H : Module.End ℝ (Ω → ℝ)),
        (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
        (∀ l : Fin ν, I.length < (Il l).length) ∧
        (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
          (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
          (fun s : ℝ => s ^ N)) ∧
        (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
        expOp (Real.rpow t (m I)) (XI I) =
          List.foldr
            (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
              LinearMap.comp e acc)
            H
            (js.map (fun j : Fin (r + 1) =>
                expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
              List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l))))) := by
  intro n Ω r a ha N hNa m hm expOp XI Xj I hI hclaim
  exact hclaim


theorem hf_edge_f8084aab22bbf826bf02 (hf_n0069 : (∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (N : ℕ) (hNa : 1 ≤ (N : ℝ) * a)
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (expOp : ℝ → Module.End ℝ (Ω → ℝ) → Module.End ℝ (Ω → ℝ))
    (XI : List (Fin (r + 1)) → Module.End ℝ (Ω → ℝ))
    (Xj : Fin (r + 1) → Module.End ℝ (Ω → ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ [])
    (hclaim :
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
        ∃ (ν : ℕ) (js : List (Fin (r + 1)))
          (ε : Fin (r + 1) → ℝ)
          (Il : Fin ν → List (Fin (r + 1)))
          (hN : Ω → ℝ → Ω)
          (H : Module.End ℝ (Ω → ℝ)),
          (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
          (∀ l : Fin ν, I.length < (Il l).length) ∧
          (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
            (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
            (fun s : ℝ => s ^ N)) ∧
          (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
          expOp (Real.rpow t (m I)) (XI I) =
            List.foldr
              (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
                LinearMap.comp e acc)
              H
              (js.map (fun j : Fin (r + 1) =>
                  expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
                List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l))))), ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∃ (ν : ℕ) (js : List (Fin (r + 1)))
        (ε : Fin (r + 1) → ℝ)
        (Il : Fin ν → List (Fin (r + 1)))
        (hN : Ω → ℝ → Ω)
        (H : Module.End ℝ (Ω → ℝ)),
        (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
        (∀ l : Fin ν, I.length < (Il l).length) ∧
        (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
          (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
          (fun s : ℝ => s ^ N)) ∧
        (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
        expOp (Real.rpow t (m I)) (XI I) =
          List.foldr
            (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
              LinearMap.comp e acc)
            H
            (js.map (fun j : Fin (r + 1) =>
                expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
              List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l)))))) (hf_n0041 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (N s : ℝ) (hN : 0 < N) (hs : 0 < s)
    (normK : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (UnivNorm : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    (hUnivNorm_nonneg : ∀ v, 0 ≤ UnivNorm v)
    (hg_smooth : ∀ t : ℝ, ContDiffOn ℝ ⊤ (fun x => g x t) K)
    (hg_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => g p.1 p.2)
      (K ×ˢ {t : ℝ | |t| ≤ 1}))
    (hg_approx : ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ t : ℝ, |t| ≤ 1 →
      ‖g x t - x‖ ≤ A * |t| ^ N)
    (hclaim : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u), ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ t : ℝ, 0 < |t| → |t| ≤ δ →
      normK (fun x => u (g x t) - u x) ≤ C * |t| ^ (N * s) * UnivNorm u)) (hf_n0064 : (∀ (k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Fin k → E →L[ℝ] E) (u : E), ‖((List.ofFn S).prod) u - u‖ ≤
      ∑ i : Fin k, ‖((List.ofFn S).take i.val).prod‖ * ‖S i u - u‖)) : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (N : ℕ) (hN : 1 ≤ a * (N : ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ []) (hIN : I.length < N)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hclaim : ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u), ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u) := by
  intro n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm N hN I hI hIN C₁ C₂ hC₁ hC₂ hclaim X s hs Xnorm u hCu hlong
  exact hclaim X s hs Xnorm u hCu hlong


theorem hf_edge_4e8c192e37287a81345b (hf_n0068 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u), ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u)) (hf_n0070 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (N : ℕ) (hN : 1 ≤ a * (N : ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ []) (hIN : I.length < N)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hclaim : ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u), ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u)) : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u) := by
  intro n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm hclaim
  exact hclaim


theorem hf_edge_14e96171f735ad9cc060 (hf_n0071 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u)) : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u) := by
  intro n Ω K hΩ hK hKΩ r a ha C₀ nrm eX XI m hm hclaim
  exact hclaim


theorem hf_edge_8a41fe7242990dbfd6ac (hf_n0073 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (AprioriEstimates : Prop)
    (hrank : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
        fun I =>
          match I.reverse with
          | [] => 0
          | j :: js =>
              js.foldl
                (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                  LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                (X j);
      ∀ x ∈ Ω,
        Submodule.span ℝ
          (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤)
    (h_estimates : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
        fun I =>
          match I.reverse with
          | [] => 0
          | j :: js =>
              js.foldl
                (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                  LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                (X j);
      (∀ x ∈ Ω,
        Submodule.span ℝ
          (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤) → AprioriEstimates), AprioriEstimates)) (hf_n0074 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))
    (hA : AprioriEstimates), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))) : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hrank : ∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤)
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_estimates : (∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤) →
      AprioriEstimates)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)) := by
  intro n Ω hΩ r X P c₀ hPform sym hrank singSupp AprioriEstimates h_estimates h_regularity
  have hA : AprioriEstimates :=
    hf_n0073 n Ω hΩ r X sym AprioriEstimates
      (by simpa only [hf_n0051] using hrank)
      (by simpa only [hf_n0051] using h_estimates)
  exact hf_n0074 n Ω P singSupp AprioriEstimates h_regularity hA


theorem hf_edge_4bba9839ff79c91bbfee (hf_n0068 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u), ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ a * (I.length : ℝ) →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₂ * t * nrm u)) (hf_n0069 : (∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (N : ℕ) (hNa : 1 ≤ (N : ℝ) * a)
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (expOp : ℝ → Module.End ℝ (Ω → ℝ) → Module.End ℝ (Ω → ℝ))
    (XI : List (Fin (r + 1)) → Module.End ℝ (Ω → ℝ))
    (Xj : Fin (r + 1) → Module.End ℝ (Ω → ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ [])
    (hclaim :
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
        ∃ (ν : ℕ) (js : List (Fin (r + 1)))
          (ε : Fin (r + 1) → ℝ)
          (Il : Fin ν → List (Fin (r + 1)))
          (hN : Ω → ℝ → Ω)
          (H : Module.End ℝ (Ω → ℝ)),
          (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
          (∀ l : Fin ν, I.length < (Il l).length) ∧
          (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
            (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
            (fun s : ℝ => s ^ N)) ∧
          (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
          expOp (Real.rpow t (m I)) (XI I) =
            List.foldr
              (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
                LinearMap.comp e acc)
              H
              (js.map (fun j : Fin (r + 1) =>
                  expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
                List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l))))), ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∃ (ν : ℕ) (js : List (Fin (r + 1)))
        (ε : Fin (r + 1) → ℝ)
        (Il : Fin ν → List (Fin (r + 1)))
        (hN : Ω → ℝ → Ω)
        (H : Module.End ℝ (Ω → ℝ)),
        (∀ j : Fin (r + 1), ε j = 1 ∨ ε j = -1) ∧
        (∀ l : Fin ν, I.length < (Il l).length) ∧
        (∀ x : Ω, Asymptotics.IsBigO (nhds (0 : ℝ))
          (fun s : ℝ => (hN x s : EuclideanSpace ℝ (Fin n)) - (x : EuclideanSpace ℝ (Fin n)))
          (fun s : ℝ => s ^ N)) ∧
        (∀ (u : Ω → ℝ) (x : Ω), H u x = u (hN x t)) ∧
        expOp (Real.rpow t (m I)) (XI I) =
          List.foldr
            (fun (e : Module.End ℝ (Ω → ℝ)) (acc : Module.End ℝ (Ω → ℝ)) =>
              LinearMap.comp e acc)
            H
            (js.map (fun j : Fin (r + 1) =>
                expOp (ε j * Real.rpow t (m [j])) (Xj j)) ++
              List.ofFn (fun l : Fin ν => expOp (Real.rpow t (m (Il l))) (XI (Il l)))))) (hf_n0070 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (N : ℕ) (hN : 1 ≤ a * (N : ℝ))
    (I : List (Fin (r + 1))) (hI : I ≠ []) (hIN : I.length < N)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hclaim : ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u), ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
      (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
      ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
        (∀ J : List (Fin (r + 1)), I.length < J.length →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            nrm (fun x => (eX (XI J) (Real.rpow t (m J))) u x - u x) ≤
              C₁ * Real.rpow t (a * (J.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                + C₂ * t * nrm u) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
          nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
            C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
              + C₂ * t * nrm u)) (hf_n0071 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u)) (hf_n0072 : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
    (nrm : (Ω → ℝ) → ℝ)
    (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (m : List (Fin (r + 1)) → ℝ)
    (hm : ∀ I : List (Fin (r + 1)), I ≠ [] → 1 ≤ m I)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
        (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
        ∀ (Xnorm : (Ω → ℝ) → Fin (r + 1) → ℝ) (u : Ω → ℝ), C₀ K u →
          ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
            ∀ I : List (Fin (r + 1)), I ≠ [] →
              nrm (fun x => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                C₁ * Real.rpow t (a * (I.length : ℝ)) * (∑ j : Fin (r + 1), Xnorm u j)
                  + C₂ * t * nrm u)) : (∀ (n : ℕ) (Ω K : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (r : ℕ) (a : ℝ) (ha : 0 < a)
    (hclaim : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (nrm Linf : (Ω → ℝ) → ℝ)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (ε : ℝ) (hε : 0 < ε),
        (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
        ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (u : Ω → ℝ), C₀ K u →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              ∀ I : List (Fin (r + 1)), I ≠ [] →
                nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (I.length : ℝ)) *
                    (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                    + C₂ * t * nrm u), ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (eX : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → ℝ → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
        (m : List (Fin (r + 1)) → ℝ)
        (nrm Linf : (Ω → ℝ) → ℝ)
        (C₀ : Set (EuclideanSpace ℝ (Fin n)) → (Ω → ℝ) → Prop)
        (ε : ℝ) (hε : 0 < ε),
        (∀ I : List (Fin (r + 1)), I ≠ [] → (I.length : ℝ) ≤ m I) →
        ∀ (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))) (s : Fin (r + 1) → ℝ),
          (∀ j : Fin (r + 1), 0 < s j ∧ s j ≤ 1) →
          ∀ (u : Ω → ℝ), C₀ K u →
            ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
              ∀ I : List (Fin (r + 1)), I ≠ [] →
                nrm (fun x : Ω => (eX (XI I) (Real.rpow t (m I))) u x - u x) ≤
                  C₁ * Real.rpow t (a * (I.length : ℝ)) *
                    (∑ j : Fin (r + 1), hf_n0063 n Ω K (fun τ : ℝ => eX (X j) τ) Linf (s j) ε u)
                    + C₂ * t * nrm u) := by
  intro n Ω K hΩ hK hKΩ r a ha hclaim
  exact hclaim


theorem hf_edge_9af7fedf39e12c7d9dfb (hf_n0073 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ)
    (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (AprioriEstimates : Prop)
    (hrank : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
        fun I =>
          match I.reverse with
          | [] => 0
          | j :: js =>
              js.foldl
                (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                  LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                (X j);
      ∀ x ∈ Ω,
        Submodule.span ℝ
          (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤)
    (h_estimates : let XI : List (Fin (r + 1)) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) :=
        fun I =>
          match I.reverse with
          | [] => 0
          | j :: js =>
              js.foldl
                (fun (acc : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (i : Fin (r + 1)) =>
                  LinearMap.comp (X i) acc - LinearMap.comp acc (X i))
                (X j);
      (∀ x ∈ Ω,
        Submodule.span ℝ
          (Set.range (fun I : List (Fin (r + 1)) => sym (XI I) x)) = ⊤) → AprioriEstimates), AprioriEstimates)) (hf_n0074 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))
    (hA : AprioriEstimates), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))) (hf_n0075 : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hrank : ∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤)
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_estimates : (∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤) →
      AprioriEstimates)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u))) : (∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (r : ℕ) (X : Fin (r + 1) → ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)))
    (P : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (c₀ : Ω → ℝ)
    (hPform : ∀ u : Ω → ℝ,
      P u = (Finset.univ.sum (fun j : Fin r => X (Fin.succ j) (X (Fin.succ j) u)))
              + X 0 u + (fun x : Ω => c₀ x * u x))
    (sym : ((Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hrank : ∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤)
    (singSupp : (Ω → ℝ) → Set Ω)
    (AprioriEstimates : Prop)
    (h_estimates : (∀ x ∈ Ω,
      Submodule.span ℝ
        (Set.range (fun I : List (Fin (r + 1)) => sym (hf_n0051 Ω r X I) x)) = ⊤) →
      AprioriEstimates)
    (h_regularity : AprioriEstimates →
      hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)), hf_n0033 n Ω (Ω → ℝ) singSupp (fun u : Ω → ℝ => P u)) := by
  exact hf_n0075

end Source_001

namespace PaperExtension

def node_n0034_operatorCommutator
    {Space : Type*}
    [AddCommGroup Space] [Module ℝ Space]
    (first second : Space →ₗ[ℝ] Space) : Space →ₗ[ℝ] Space :=
  first.comp second - second.comp first

end PaperExtension

namespace PaperProgress

theorem operatorCommutator_antisymm
    {Space : Type*} [AddCommGroup Space] [Module ℝ Space]
    (first second : Space →ₗ[ℝ] Space) :
    PaperExtension.node_n0034_operatorCommutator first second =
      -PaperExtension.node_n0034_operatorCommutator second first := by
  unfold PaperExtension.node_n0034_operatorCommutator
  abel

end PaperProgress

namespace PaperProgress

theorem operatorCommutator_jacobi
    {Space : Type*} [AddCommGroup Space] [Module ℝ Space]
    (first second third : Space →ₗ[ℝ] Space) :
    PaperExtension.node_n0034_operatorCommutator first
        (PaperExtension.node_n0034_operatorCommutator second third) +
      PaperExtension.node_n0034_operatorCommutator second
        (PaperExtension.node_n0034_operatorCommutator third first) +
      PaperExtension.node_n0034_operatorCommutator third
        (PaperExtension.node_n0034_operatorCommutator first second) = 0 := by
  unfold PaperExtension.node_n0034_operatorCommutator
  simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc]
  abel

end PaperProgress

open scoped BigOperators

open NormedSpace

namespace Hormander

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]

theorem norm_pow_le' (x : 𝔸) : ∀ n : ℕ, ‖x ^ n‖ ≤ ‖x‖ ^ n
  | 0 => by
      simp
  | n + 1 => by
      rw [pow_succ, pow_succ]
      calc ‖x ^ n * x‖ ≤ ‖x ^ n‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ ‖x‖ ^ n * ‖x‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le' x n) (norm_nonneg x)

variable [CompleteSpace 𝔸]

noncomputable def expTerm (x : 𝔸) (n : ℕ) : 𝔸 := ((Nat.factorial n : ℝ))⁻¹ • x ^ n

lemma hasSum_expTerm (x : 𝔸) : HasSum (fun n : ℕ => expTerm x n) (exp x) :=
  NormedSpace.exp_series_hasSum_exp' x

theorem norm_exp_le_exp_norm (x : 𝔸) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have hs : HasSum (fun n : ℕ => expTerm x n) (exp x) := hasSum_expTerm x
  have hnorm : Summable fun n : ℕ => ‖expTerm x n‖ := by
    simpa [expTerm] using NormedSpace.norm_expSeries_summable' x
  have hsum2 : Summable fun n : ℕ => ‖x‖ ^ n / (Nat.factorial n : ℝ) :=
    Real.summable_pow_div_factorial ‖x‖
  have hterm : ∀ n : ℕ, ‖expTerm x n‖ ≤ ‖x‖ ^ n / (Nat.factorial n : ℝ) := by
    intro n
    have hsm : ‖expTerm x n‖ =
        ((Nat.factorial n : ℝ))⁻¹ * ‖x ^ n‖ := by
      rw [expTerm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [hsm]
    have hinv : (0 : ℝ) ≤ ((Nat.factorial n : ℝ))⁻¹ := by positivity
    calc ((Nat.factorial n : ℝ))⁻¹ * ‖x ^ n‖
        ≤ ((Nat.factorial n : ℝ))⁻¹ * ‖x‖ ^ n :=
          mul_le_mul_of_nonneg_left (norm_pow_le' x n) hinv
      _ = ‖x‖ ^ n / (Nat.factorial n : ℝ) := by rw [div_eq_mul_inv, mul_comm]
  calc ‖exp x‖ = ‖∑' n : ℕ, expTerm x n‖ := by rw [hs.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖expTerm x n‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, ‖x‖ ^ n / (Nat.factorial n : ℝ) :=
        Summable.tsum_le_tsum hterm hnorm hsum2
    _ = Real.exp ‖x‖ := by
        have h3 : HasSum (fun n : ℕ => ((Nat.factorial n : ℝ))⁻¹ • (‖x‖ : ℝ) ^ n)
            (exp (‖x‖ : ℝ)) := NormedSpace.exp_series_hasSum_exp' (‖x‖ : ℝ)
        have h4 : HasSum (fun n : ℕ => ‖x‖ ^ n / (Nat.factorial n : ℝ))
            (exp (‖x‖ : ℝ)) := by
          simpa [div_eq_mul_inv, mul_comm] using h3
        rw [h4.tsum_eq, Real.exp_eq_exp_ℝ]

lemma inv_factorial_le_inv_factorial (n k : ℕ) (h : n ≤ k) :
    ((Nat.factorial k : ℝ))⁻¹ ≤ ((Nat.factorial n : ℝ))⁻¹ := by
  have hposn : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hposk : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hle : ((Nat.factorial n : ℝ)) ≤ ((Nat.factorial k : ℝ)) := by
    exact_mod_cast Nat.factorial_le h
  exact (inv_le_inv₀ hposk hposn).mpr hle

theorem norm_exp_sub_one_sub_self_le (x : 𝔸) :
    ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hs : HasSum (fun n : ℕ => expTerm x n) (exp x) := hasSum_expTerm x
  have hshift : HasSum (fun n : ℕ => expTerm x (n + 2))
      (exp x - ∑ i ∈ Finset.range 2, expTerm x i) :=
    (hasSum_nat_add_iff' 2).mpr hs
  have htwo : (∑ i ∈ Finset.range 2, expTerm x i) = 1 + x := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [expTerm]
  rw [htwo] at hshift
  have hnorm : Summable fun n : ℕ => ‖expTerm x (n + 2)‖ := by
    have h0 : Summable fun n : ℕ => ‖expTerm x n‖ := by
      simpa [expTerm] using NormedSpace.norm_expSeries_summable' x
    exact (summable_nat_add_iff 2).mpr h0
  have hbound : ∀ n : ℕ, ‖expTerm x (n + 2)‖ ≤
      ‖x‖ ^ 2 * (‖x‖ ^ n / (Nat.factorial n : ℝ)) := by
    intro n
    have hsm : ‖expTerm x (n + 2)‖ =
        (((Nat.factorial (n + 2) : ℕ)) : ℝ)⁻¹ * ‖x ^ (n + 2)‖ := by
      rw [expTerm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [hsm]
    have hinv : (0 : ℝ) ≤ (((Nat.factorial (n + 2) : ℕ)) : ℝ)⁻¹ := by positivity
    have hfac : (((Nat.factorial (n + 2) : ℕ)) : ℝ)⁻¹ ≤ ((Nat.factorial n : ℕ) : ℝ)⁻¹ :=
      inv_factorial_le_inv_factorial n (n + 2) (by omega)
    have hx2 : (0 : ℝ) ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hxnn : (0 : ℝ) ≤ ‖x‖ ^ n := pow_nonneg (norm_nonneg x) n
    have h1 : (((Nat.factorial (n + 2) : ℕ)) : ℝ)⁻¹ * ‖x ^ (n + 2)‖
        ≤ (((Nat.factorial (n + 2) : ℕ)) : ℝ)⁻¹ * (‖x‖ ^ 2 * ‖x‖ ^ n) := by
      have hp : ‖x ^ (n + 2)‖ ≤ ‖x‖ ^ (n + 2) := norm_pow_le' x (n + 2)
      have hpow : ‖x‖ ^ (n + 2) = ‖x‖ ^ 2 * ‖x‖ ^ n := by rw [pow_add, mul_comm]
      rw [hpow] at hp
      exact mul_le_mul_of_nonneg_left hp hinv
    have hfac' : (((Nat.factorial (n + 2) : ℕ)) : ℝ)⁻¹ * ‖x‖ ^ n
        ≤ ((Nat.factorial n : ℕ) : ℝ)⁻¹ * ‖x‖ ^ n :=
      mul_le_mul_of_nonneg_right hfac hxnn
    have h2 : (((Nat.factorial (n + 2) : ℕ)) : ℝ)⁻¹ * (‖x‖ ^ 2 * ‖x‖ ^ n)
        ≤ ‖x‖ ^ 2 * (((Nat.factorial n : ℕ) : ℝ)⁻¹ * ‖x‖ ^ n) := by
      calc (((Nat.factorial (n + 2) : ℕ)) : ℝ)⁻¹ * (‖x‖ ^ 2 * ‖x‖ ^ n)
          = ‖x‖ ^ 2 * ((((Nat.factorial (n + 2) : ℕ)) : ℝ)⁻¹ * ‖x‖ ^ n) := by
            rw [mul_left_comm]
        _ ≤ ‖x‖ ^ 2 * (((Nat.factorial n : ℕ) : ℝ)⁻¹ * ‖x‖ ^ n) :=
            mul_le_mul_of_nonneg_left hfac' hx2
    have h3 : ‖x‖ ^ 2 * (((Nat.factorial n : ℕ) : ℝ)⁻¹ * ‖x‖ ^ n)
        = ‖x‖ ^ 2 * (‖x‖ ^ n / (Nat.factorial n : ℝ)) := by
      rw [div_eq_mul_inv, mul_comm ((Nat.factorial n : ℝ))⁻¹ (‖x‖ ^ n)]
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hsum_bound : Summable fun n : ℕ => ‖x‖ ^ 2 * (‖x‖ ^ n / (Nat.factorial n : ℝ)) := by
    have h := (Real.summable_pow_div_factorial ‖x‖).mul_left (‖x‖ ^ 2)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  calc ‖exp x - 1 - x‖ = ‖∑' n : ℕ, expTerm x (n + 2)‖ := by
        rw [hshift.tsum_eq]
        congr 1
        abel
    _ ≤ ∑' n : ℕ, ‖expTerm x (n + 2)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, ‖x‖ ^ 2 * (‖x‖ ^ n / (Nat.factorial n : ℝ)) :=
        Summable.tsum_le_tsum hbound hnorm hsum_bound
    _ = ‖x‖ ^ 2 * ∑' n : ℕ, (‖x‖ ^ n / (Nat.factorial n : ℝ)) := by
        rw [tsum_mul_left]
    _ = ‖x‖ ^ 2 * Real.exp ‖x‖ := by
        have h3 : HasSum (fun n : ℕ => ((Nat.factorial n : ℝ))⁻¹ • (‖x‖ : ℝ) ^ n)
            (exp (‖x‖ : ℝ)) := NormedSpace.exp_series_hasSum_exp' (‖x‖ : ℝ)
        have h4 : HasSum (fun n : ℕ => ‖x‖ ^ n / (Nat.factorial n : ℝ))
            (exp (‖x‖ : ℝ)) := by
          simpa [div_eq_mul_inv, mul_comm] using h3
        rw [h4.tsum_eq, Real.exp_eq_exp_ℝ]

theorem norm_exp_sub_one_le (x : 𝔸) :
    ‖exp x - 1‖ ≤ ‖x‖ * (1 + ‖x‖ * Real.exp ‖x‖) := by
  have h := norm_exp_sub_one_sub_self_le x
  calc ‖exp x - 1‖ = ‖(exp x - 1 - x) + x‖ := by abel_nf
    _ ≤ ‖exp x - 1 - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ + ‖x‖ := by linarith [norm_nonneg x]
    _ = ‖x‖ * (1 + ‖x‖ * Real.exp ‖x‖) := by ring

end Hormander

open scoped BigOperators

set_option maxHeartbeats 1000000

open NormedSpace

namespace Hormander

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]
  [CompleteSpace 𝔸]

theorem bch_order_two (X Y : 𝔸) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖exp (-(t • X)) * exp (-(t • Y)) * exp (t • (X + Y)) - 1‖ ≤ C * t ^ 2 := by
  set M : ℝ := max ‖X‖ ‖Y‖ with hMdef
  have hM0 : 0 ≤ M := le_trans (norm_nonneg X) (le_max_left _ _)
  have hX : ‖X‖ ≤ M := le_max_left _ _
  have hY : ‖Y‖ ≤ M := le_max_right _ _
  have hS : ‖X + Y‖ ≤ 2 * M := by
    calc ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := norm_add_le _ _
      _ ≤ 2 * M := by linarith
  set K2 : ℝ := M * (1 + M * Real.exp M) with hK2def
  set K3 : ℝ := 2 * M * (1 + 2 * M * Real.exp (2 * M)) with hK3def
  set C : ℝ := M * Real.exp (2 * M) * K2 + 2 * M * K3 + M ^ 2 * Real.exp (4 * M) +
      M ^ 2 * Real.exp (3 * M) + 4 * M ^ 2 * Real.exp (2 * M) with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    have e1 : (0 : ℝ) ≤ Real.exp (2 * M) := (Real.exp_pos _).le
    have e2 : (0 : ℝ) ≤ Real.exp (4 * M) := (Real.exp_pos _).le
    have e3 : (0 : ℝ) ≤ Real.exp (3 * M) := (Real.exp_pos _).le
    have hK2 : 0 ≤ K2 := by
      rw [hK2def]
      have : (0 : ℝ) ≤ Real.exp M := (Real.exp_pos _).le
      positivity
    have hK3 : 0 ≤ K3 := by
      rw [hK3def]
      have : (0 : ℝ) ≤ Real.exp (2 * M) := (Real.exp_pos _).le
      positivity
    positivity
  refine ⟨C, hC0, ?_⟩
  intro t ht0 ht1
  
  let T : 𝔸 := algebraMap ℝ 𝔸 t
  have hTnorm : ‖T‖ = t := by
    show ‖algebraMap ℝ 𝔸 t‖ = t
    rw [norm_algebraMap]
    simp [Real.norm_eq_abs, abs_of_nonneg ht0]
  have htX : ‖T * X‖ ≤ t * M := by
    calc ‖T * X‖ ≤ ‖T‖ * ‖X‖ := norm_mul_le _ _
      _ = t * ‖X‖ := by rw [hTnorm]
      _ ≤ t * M := mul_le_mul_of_nonneg_left hX ht0
  have htY : ‖T * Y‖ ≤ t * M := by
    calc ‖T * Y‖ ≤ ‖T‖ * ‖Y‖ := norm_mul_le _ _
      _ = t * ‖Y‖ := by rw [hTnorm]
      _ ≤ t * M := mul_le_mul_of_nonneg_left hY ht0
  have htS : ‖T * (X + Y)‖ ≤ t * (2 * M) := by
    have h : T * (X + Y) = T * X + T * Y := mul_add T X Y
    rw [h]
    calc ‖T * X + T * Y‖ ≤ ‖T * X‖ + ‖T * Y‖ := norm_add_le _ _
      _ ≤ t * M + t * M := add_le_add htX htY
      _ = t * (2 * M) := by ring
  
  let e1 : 𝔸 := exp (-(T * X))
  let e2 : 𝔸 := exp (-(T * Y))
  let e3 : 𝔸 := exp (T * (X + Y))
  let r1 : 𝔸 := e1 - (1 - T * X)
  let r2 : 𝔸 := e2 - (1 - T * Y)
  let r3 : 𝔸 := e3 - (1 + T * (X + Y))
  
  have hte1 : -(t • X) = -(T * X) := by
    rw [Algebra.smul_def]
  have hte2 : -(t • Y) = -(T * Y) := by
    rw [Algebra.smul_def]
  have hte3 : t • (X + Y) = T * (X + Y) := by
    rw [Algebra.smul_def]
  
  have he1 : ‖e1‖ ≤ Real.exp M := by
    calc ‖e1‖ = ‖exp (-(T * X))‖ := rfl
      _ ≤ Real.exp ‖-(T * X)‖ := norm_exp_le_exp_norm _
      _ = Real.exp ‖T * X‖ := by rw [norm_neg]
      _ ≤ Real.exp (t * M) := Real.exp_le_exp.mpr htX
      _ ≤ Real.exp M := Real.exp_le_exp.mpr (by nlinarith [ht0, ht1, hM0])
  have he2 : ‖e2‖ ≤ Real.exp M := by
    calc ‖e2‖ = ‖exp (-(T * Y))‖ := rfl
      _ ≤ Real.exp ‖-(T * Y)‖ := norm_exp_le_exp_norm _
      _ = Real.exp ‖T * Y‖ := by rw [norm_neg]
      _ ≤ Real.exp (t * M) := Real.exp_le_exp.mpr htY
      _ ≤ Real.exp M := Real.exp_le_exp.mpr (by nlinarith [ht0, ht1, hM0])
  have he3 : ‖e3‖ ≤ Real.exp (2 * M) := by
    calc ‖e3‖ = ‖exp (T * (X + Y))‖ := rfl
      _ ≤ Real.exp ‖T * (X + Y)‖ := norm_exp_le_exp_norm _
      _ ≤ Real.exp (t * (2 * M)) := Real.exp_le_exp.mpr htS
      _ ≤ Real.exp (2 * M) := Real.exp_le_exp.mpr (by nlinarith [ht0, ht1, hM0])
  have he2sub : ‖e2 - 1‖ ≤ t * K2 := by
    have h := norm_exp_sub_one_le (-(T * Y))
    have harg : ‖-(T * Y)‖ = ‖T * Y‖ := norm_neg _
    rw [harg] at h
    have ha : ‖T * Y‖ ≤ t * M := htY
    have haM : ‖T * Y‖ ≤ M := le_trans ha (by nlinarith [ht0, ht1, hM0])
    have hexp : Real.exp ‖T * Y‖ ≤ Real.exp M :=
      Real.exp_le_exp.mpr haM
    have hexp0 : (0 : ℝ) < Real.exp ‖T * Y‖ := Real.exp_pos _
    have hprod : ‖T * Y‖ * Real.exp ‖T * Y‖ ≤ M * Real.exp M :=
      mul_le_mul haM hexp (le_of_lt hexp0) hM0
    have hfac : 1 + ‖T * Y‖ * Real.exp ‖T * Y‖ ≤ 1 + M * Real.exp M := by linarith
    have hfac0 : (0 : ℝ) ≤ 1 + ‖T * Y‖ * Real.exp ‖T * Y‖ := by positivity
    have hstep : ‖T * Y‖ * (1 + ‖T * Y‖ * Real.exp ‖T * Y‖) ≤
        (t * M) * (1 + M * Real.exp M) :=
      mul_le_mul ha hfac hfac0 (by nlinarith [ht0, hM0])
    rw [hK2def]
    have heq : (t * M) * (1 + M * Real.exp M) = t * (M * (1 + M * Real.exp M)) := by ring
    linarith [h, hstep, heq]
  have he3sub : ‖e3 - 1‖ ≤ t * K3 := by
    have h := norm_exp_sub_one_le (T * (X + Y))
    have ha : ‖T * (X + Y)‖ ≤ t * (2 * M) := htS
    have haM : ‖T * (X + Y)‖ ≤ 2 * M := le_trans ha (by nlinarith [ht0, ht1, hM0])
    have hexp : Real.exp ‖T * (X + Y)‖ ≤ Real.exp (2 * M) :=
      Real.exp_le_exp.mpr haM
    have hexp0 : (0 : ℝ) < Real.exp ‖T * (X + Y)‖ := Real.exp_pos _
    have hprod : ‖T * (X + Y)‖ * Real.exp ‖T * (X + Y)‖ ≤ (2 * M) * Real.exp (2 * M) :=
      mul_le_mul haM hexp (le_of_lt hexp0) (by nlinarith [hM0])
    have hfac : 1 + ‖T * (X + Y)‖ * Real.exp ‖T * (X + Y)‖ ≤ 1 + (2 * M) * Real.exp (2 * M) := by
      linarith
    have hfac0 : (0 : ℝ) ≤ 1 + ‖T * (X + Y)‖ * Real.exp ‖T * (X + Y)‖ := by positivity
    have hstep : ‖T * (X + Y)‖ * (1 + ‖T * (X + Y)‖ * Real.exp ‖T * (X + Y)‖) ≤
        (t * (2 * M)) * (1 + (2 * M) * Real.exp (2 * M)) :=
      mul_le_mul ha hfac hfac0 (by nlinarith [ht0, hM0])
    rw [hK3def]
    have heq : (t * (2 * M)) * (1 + (2 * M) * Real.exp (2 * M)) =
        t * (2 * M * (1 + 2 * M * Real.exp (2 * M))) := by ring
    linarith [h, hstep, heq]
  have hr1 : ‖r1‖ ≤ t ^ 2 * (M ^ 2 * Real.exp M) := by
    have h := norm_exp_sub_one_sub_self_le (-(T * X))
    have hr1eq : r1 = exp (-(T * X)) - 1 - (-(T * X)) := by
      simp only [r1, e1]
      abel
    rw [hr1eq]
    calc ‖exp (-(T * X)) - 1 - (-(T * X))‖
        ≤ ‖-(T * X)‖ ^ 2 * Real.exp ‖-(T * X)‖ := h
      _ = ‖T * X‖ ^ 2 * Real.exp ‖T * X‖ := by rw [norm_neg]
      _ ≤ (t * M) ^ 2 * Real.exp M := by
          have h2 : ‖T * X‖ ^ 2 ≤ (t * M) ^ 2 := by
            apply pow_le_pow_left₀ (norm_nonneg _) htX
          have hexp : Real.exp ‖T * X‖ ≤ Real.exp M :=
            Real.exp_le_exp.mpr (le_trans htX (by nlinarith [ht0, ht1, hM0]))
          have : (0 : ℝ) ≤ ‖T * X‖ ^ 2 := sq_nonneg _
          nlinarith [h2, hexp, Real.exp_pos M]
      _ = t ^ 2 * (M ^ 2 * Real.exp M) := by ring
  have hr2 : ‖r2‖ ≤ t ^ 2 * (M ^ 2 * Real.exp M) := by
    have h := norm_exp_sub_one_sub_self_le (-(T * Y))
    have hr2eq : r2 = exp (-(T * Y)) - 1 - (-(T * Y)) := by
      simp only [r2, e2]
      abel
    rw [hr2eq]
    calc ‖exp (-(T * Y)) - 1 - (-(T * Y))‖
        ≤ ‖-(T * Y)‖ ^ 2 * Real.exp ‖-(T * Y)‖ := h
      _ = ‖T * Y‖ ^ 2 * Real.exp ‖T * Y‖ := by rw [norm_neg]
      _ ≤ (t * M) ^ 2 * Real.exp M := by
          have h2 : ‖T * Y‖ ^ 2 ≤ (t * M) ^ 2 := by
            apply pow_le_pow_left₀ (norm_nonneg _) htY
          have hexp : Real.exp ‖T * Y‖ ≤ Real.exp M :=
            Real.exp_le_exp.mpr (le_trans htY (by nlinarith [ht0, ht1, hM0]))
          have : (0 : ℝ) ≤ ‖T * Y‖ ^ 2 := sq_nonneg _
          nlinarith [h2, hexp, Real.exp_pos M]
      _ = t ^ 2 * (M ^ 2 * Real.exp M) := by ring
  have hr3 : ‖r3‖ ≤ t ^ 2 * (4 * M ^ 2 * Real.exp (2 * M)) := by
    have h := norm_exp_sub_one_sub_self_le (T * (X + Y))
    have hr3eq : r3 = exp (T * (X + Y)) - 1 - T * (X + Y) := by
      simp only [r3, e3]
      abel
    rw [hr3eq]
    calc ‖exp (T * (X + Y)) - 1 - T * (X + Y)‖
        ≤ ‖T * (X + Y)‖ ^ 2 * Real.exp ‖T * (X + Y)‖ := h
      _ ≤ (t * (2 * M)) ^ 2 * Real.exp (2 * M) := by
          have h2 : ‖T * (X + Y)‖ ^ 2 ≤ (t * (2 * M)) ^ 2 := by
            apply pow_le_pow_left₀ (norm_nonneg _) htS
          have hexp : Real.exp ‖T * (X + Y)‖ ≤ Real.exp (2 * M) :=
            Real.exp_le_exp.mpr (le_trans htS (by nlinarith [ht0, ht1, hM0]))
          have : (0 : ℝ) ≤ ‖T * (X + Y)‖ ^ 2 := sq_nonneg _
          nlinarith [h2, hexp, Real.exp_pos (2 * M)]
      _ = t ^ 2 * (4 * M ^ 2 * Real.exp (2 * M)) := by ring
  
  have he1r : e1 = 1 - T * X + r1 := by
    simp only [r1]; abel
  have he2r : e2 = 1 - T * Y + r2 := by
    simp only [r2]; abel
  have he3r : e3 = 1 + T * (X + Y) + r3 := by
    simp only [r3]; abel
  have hId : e1 * e2 * e3 - 1 =
      -(T * (X * (e2 - 1) * e3 + (X + Y) * (e3 - 1))) +
        (r1 * e2 * e3 + r2 * e3 + r3) := by
    rw [he1r, he2r, he3r]
    noncomm_ring
  
  have hTerm1 : ‖X * (e2 - 1) * e3‖ ≤ M * Real.exp (2 * M) * (t * K2) := by
    calc ‖X * (e2 - 1) * e3‖ ≤ ‖X * (e2 - 1)‖ * ‖e3‖ := norm_mul_le _ _
      _ ≤ (‖X‖ * ‖e2 - 1‖) * ‖e3‖ := by
          gcongr
          exact norm_mul_le X (e2 - 1)
      _ ≤ (M * (t * K2)) * Real.exp (2 * M) := by gcongr
      _ = M * Real.exp (2 * M) * (t * K2) := by ring
  have hTerm2 : ‖(X + Y) * (e3 - 1)‖ ≤ 2 * M * (t * K3) := by
    calc ‖(X + Y) * (e3 - 1)‖ ≤ ‖X + Y‖ * ‖e3 - 1‖ := norm_mul_le _ _
      _ ≤ (2 * M) * (t * K3) := by gcongr
      _ = 2 * M * (t * K3) := by ring
  have hR1 : ‖r1 * e2 * e3‖ ≤ t ^ 2 * (M ^ 2 * Real.exp (4 * M)) := by
    calc ‖r1 * e2 * e3‖ ≤ ‖r1 * e2‖ * ‖e3‖ := norm_mul_le _ _
      _ ≤ (‖r1‖ * ‖e2‖) * ‖e3‖ := by
          gcongr
          exact norm_mul_le r1 e2
      _ ≤ (t ^ 2 * (M ^ 2 * Real.exp M) * Real.exp M) * Real.exp (2 * M) := by
          gcongr
      _ = t ^ 2 * (M ^ 2 * Real.exp (4 * M)) := by
          have hexp : Real.exp M * Real.exp M * Real.exp (2 * M) = Real.exp (4 * M) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          calc t ^ 2 * (M ^ 2 * Real.exp M) * Real.exp M * Real.exp (2 * M)
              = t ^ 2 * M ^ 2 * (Real.exp M * Real.exp M * Real.exp (2 * M)) := by ring
            _ = t ^ 2 * M ^ 2 * Real.exp (4 * M) := by rw [hexp]
            _ = t ^ 2 * (M ^ 2 * Real.exp (4 * M)) := by ring
  have hR2 : ‖r2 * e3‖ ≤ t ^ 2 * (M ^ 2 * Real.exp (3 * M)) := by
    calc ‖r2 * e3‖ ≤ ‖r2‖ * ‖e3‖ := norm_mul_le _ _
      _ ≤ (t ^ 2 * (M ^ 2 * Real.exp M)) * Real.exp (2 * M) := by gcongr
      _ = t ^ 2 * (M ^ 2 * Real.exp (3 * M)) := by
          have hexp : Real.exp M * Real.exp (2 * M) = Real.exp (3 * M) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc t ^ 2 * (M ^ 2 * Real.exp M) * Real.exp (2 * M)
              = t ^ 2 * M ^ 2 * (Real.exp M * Real.exp (2 * M)) := by ring
            _ = t ^ 2 * M ^ 2 * Real.exp (3 * M) := by rw [hexp]
            _ = t ^ 2 * (M ^ 2 * Real.exp (3 * M)) := by ring
  have hR3 : ‖r3‖ ≤ t ^ 2 * (4 * M ^ 2 * Real.exp (2 * M)) := hr3
  
  have hbound1 : ‖e1 * e2 * e3 - 1‖ ≤
      t * (M * Real.exp (2 * M) * (t * K2) + 2 * M * (t * K3)) +
        (t ^ 2 * (M ^ 2 * Real.exp (4 * M)) + t ^ 2 * (M ^ 2 * Real.exp (3 * M)) +
          t ^ 2 * (4 * M ^ 2 * Real.exp (2 * M))) := by
    calc ‖e1 * e2 * e3 - 1‖
        = ‖-(T * (X * (e2 - 1) * e3 + (X + Y) * (e3 - 1))) +
            (r1 * e2 * e3 + r2 * e3 + r3)‖ := by rw [hId]
      _ ≤ ‖-(T * (X * (e2 - 1) * e3 + (X + Y) * (e3 - 1)))‖ +
            ‖r1 * e2 * e3 + r2 * e3 + r3‖ := norm_add_le _ _
      _ = ‖T * (X * (e2 - 1) * e3 + (X + Y) * (e3 - 1))‖ +
            ‖r1 * e2 * e3 + r2 * e3 + r3‖ := by rw [norm_neg]
      _ ≤ t * ‖X * (e2 - 1) * e3 + (X + Y) * (e3 - 1)‖ +
            (‖r1 * e2 * e3‖ + ‖r2 * e3‖ + ‖r3‖) := by
          have h1 : ‖T * (X * (e2 - 1) * e3 + (X + Y) * (e3 - 1))‖
              ≤ t * ‖X * (e2 - 1) * e3 + (X + Y) * (e3 - 1)‖ := by
            calc ‖T * (X * (e2 - 1) * e3 + (X + Y) * (e3 - 1))‖
                ≤ ‖T‖ * ‖X * (e2 - 1) * e3 + (X + Y) * (e3 - 1)‖ := norm_mul_le _ _
              _ = t * ‖X * (e2 - 1) * e3 + (X + Y) * (e3 - 1)‖ := by rw [hTnorm]
          have h2 : ‖r1 * e2 * e3 + r2 * e3 + r3‖ ≤
              ‖r1 * e2 * e3‖ + ‖r2 * e3‖ + ‖r3‖ := by
            calc ‖r1 * e2 * e3 + r2 * e3 + r3‖
                ≤ ‖r1 * e2 * e3 + r2 * e3‖ + ‖r3‖ := norm_add_le _ _
              _ ≤ (‖r1 * e2 * e3‖ + ‖r2 * e3‖) + ‖r3‖ := by
                  have := norm_add_le (r1 * e2 * e3) (r2 * e3)
                  linarith
          linarith [h1, h2]
      _ ≤ t * (M * Real.exp (2 * M) * (t * K2) + 2 * M * (t * K3)) +
            (t ^ 2 * (M ^ 2 * Real.exp (4 * M)) + t ^ 2 * (M ^ 2 * Real.exp (3 * M)) +
              t ^ 2 * (4 * M ^ 2 * Real.exp (2 * M))) := by
          have h1 : ‖X * (e2 - 1) * e3 + (X + Y) * (e3 - 1)‖ ≤
              M * Real.exp (2 * M) * (t * K2) + 2 * M * (t * K3) :=
            le_trans (norm_add_le _ _) (add_le_add hTerm1 hTerm2)
          have h2 : ‖r1 * e2 * e3‖ + ‖r2 * e3‖ + ‖r3‖ ≤
              t ^ 2 * (M ^ 2 * Real.exp (4 * M)) + t ^ 2 * (M ^ 2 * Real.exp (3 * M)) +
                t ^ 2 * (4 * M ^ 2 * Real.exp (2 * M)) := by
            linarith [hR1, hR2, hR3]
          have hmul : t * ‖X * (e2 - 1) * e3 + (X + Y) * (e3 - 1)‖ ≤
              t * (M * Real.exp (2 * M) * (t * K2) + 2 * M * (t * K3)) :=
            mul_le_mul_of_nonneg_left h1 ht0
          linarith [hmul, h2]
  have hbound2 : t * (M * Real.exp (2 * M) * (t * K2) + 2 * M * (t * K3)) +
        (t ^ 2 * (M ^ 2 * Real.exp (4 * M)) + t ^ 2 * (M ^ 2 * Real.exp (3 * M)) +
          t ^ 2 * (4 * M ^ 2 * Real.exp (2 * M))) = C * t ^ 2 := by
    rw [hCdef]
    ring
  
  have hEq : exp (-(t • X)) * exp (-(t • Y)) * exp (t • (X + Y)) - 1 =
      e1 * e2 * e3 - 1 := by
    rw [hte1, hte2, hte3]
  rw [hEq]
  calc ‖e1 * e2 * e3 - 1‖ ≤
      t * (M * Real.exp (2 * M) * (t * K2) + 2 * M * (t * K3)) +
        (t ^ 2 * (M ^ 2 * Real.exp (4 * M)) + t ^ 2 * (M ^ 2 * Real.exp (3 * M)) +
          t ^ 2 * (4 * M ^ 2 * Real.exp (2 * M))) := hbound1
    _ = C * t ^ 2 := hbound2

end Hormander

open scoped FourierTransform ComplexConjugate LineDeriv ComplexInnerProductSpace RealInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def schwartzInner (f g : 𝓢(V, ℂ)) : ℂ := ∫ x, inner ℂ (f x) (g x)

@[simp] lemma schwartzInner_apply (f g : 𝓢(V, ℂ)) :
    schwartzInner f g = ∫ x, inner ℂ (f x) (g x) := rfl

theorem schwartzInner_fourier (f g : 𝓢(V, ℂ)) :
    schwartzInner (𝓕 f) (𝓕 g) = schwartzInner f g := by
  simpa [schwartzInner] using SchwartzMap.integral_inner_fourier_fourier f g

noncomputable def schwartzL2NormSq (f : 𝓢(V, ℂ)) : ℝ := ∫ x, ‖f x‖ ^ 2

noncomputable def schwartzL2Norm (f : 𝓢(V, ℂ)) : ℝ := Real.sqrt (schwartzL2NormSq f)

lemma schwartzL2NormSq_nonneg (f : 𝓢(V, ℂ)) : 0 ≤ schwartzL2NormSq f :=
  integral_nonneg fun _ => sq_nonneg _

theorem schwartzL2Norm_fourier (f : 𝓢(V, ℂ)) :
    schwartzL2Norm (𝓕 f) = schwartzL2Norm f := by
  unfold schwartzL2Norm schwartzL2NormSq
  rw [SchwartzMap.integral_norm_sq_fourier]

lemma hasTemperateGrowth_inner (m : V) : Function.HasTemperateGrowth (fun x : V => inner ℝ x m) :=
  ((innerSL ℝ).flip m).hasTemperateGrowth

lemma inner_mul_left (c z w : ℂ) :
    inner ℂ (c * z) w = (starRingEnd ℂ) c * inner ℂ z w := by
  rw [show c * z = c • z from (smul_eq_mul c z).symm]
  rw [inner_smul_left]

lemma inner_mul_right (c z w : ℂ) :
    inner ℂ z (c * w) = c * inner ℂ z w := by
  rw [show c * w = c • w from (smul_eq_mul c w).symm]
  rw [inner_smul_right]

theorem fourier_lineDerivOp_apply (f : 𝓢(V, ℂ)) (m : V) (x : V) :
    𝓕 (∂_{m} f) x =
      (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x m : ℂ)) * 𝓕 f x := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp only [ContinuousLinearMap.smul_apply,
    SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_inner m) (𝓕 f)]
  rw [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

lemma conj_two_pi_I_mul_inner (x m : V) :
    (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x m : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x m : ℂ)) := by
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem lineDerivOp_skew_adjoint (f g : 𝓢(V, ℂ)) (m : V) :
    (∫ x, inner ℂ ((∂_{m} f) x) (g x)) = -(∫ x, inner ℂ (f x) ((∂_{m} g) x)) := by
  have h1 : (∫ x, inner ℂ (f x) (g x)) = ∫ x, inner ℂ ((𝓕 f) x) ((𝓕 g) x) :=
    (SchwartzMap.integral_inner_fourier_fourier f g).symm
  have h2 : (∫ x, inner ℂ ((∂_{m} f) x) (g x)) = ∫ x, inner ℂ ((𝓕 (∂_{m} f)) x) ((𝓕 g) x) :=
    (SchwartzMap.integral_inner_fourier_fourier (∂_{m} f) g).symm
  have h3 : (∫ x, inner ℂ (f x) ((∂_{m} g) x)) = ∫ x, inner ℂ ((𝓕 f) x) ((𝓕 (∂_{m} g)) x) :=
    (SchwartzMap.integral_inner_fourier_fourier f (∂_{m} g)).symm
  rw [h2, h3]
  
  have e1 : (∫ x, inner ℂ ((𝓕 (∂_{m} f)) x) ((𝓕 g) x)) =
      ∫ x, (starRingEnd ℂ) (2 * Real.pi * Complex.I * (inner ℝ x m : ℂ)) *
        inner ℂ ((𝓕 f) x) ((𝓕 g) x) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [fourier_lineDerivOp_apply, inner_mul_left]
  have e2 : (∫ x, inner ℂ ((𝓕 f) x) ((𝓕 (∂_{m} g)) x)) =
      ∫ x, (2 * Real.pi * Complex.I * (inner ℝ x m : ℂ)) * inner ℂ ((𝓕 f) x) ((𝓕 g) x) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [fourier_lineDerivOp_apply, inner_mul_right]
  rw [e1, e2]
  have e3 : (∫ x, (starRingEnd ℂ) (2 * Real.pi * Complex.I * (inner ℝ x m : ℂ)) *
        inner ℂ ((𝓕 f) x) ((𝓕 g) x)) =
      ∫ x, -(2 * Real.pi * Complex.I * (inner ℝ x m : ℂ)) * inner ℂ ((𝓕 f) x) ((𝓕 g) x) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [conj_two_pi_I_mul_inner]
  rw [e3, ← integral_neg]
  congr 1
  funext x
  ring

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def IsFlow (X : V → V) (f : V → ℝ → V) : Prop :=
  (∀ x, f x 0 = x) ∧ (∀ x t, HasDerivAt (fun s => f x s) (X (f x t)) t)

noncomputable def fieldDeriv (X : V → V) (u : V → ℂ) (y : V) : ℂ :=
  fderiv ℝ u y (X y)

theorem flow_hasDerivAt (X : V → V) (f : V → ℝ → V) (hf : IsFlow X f)
    (u : V → ℂ) (hu : Differentiable ℝ u) (x : V) (t : ℝ) :
    HasDerivAt (fun s => u (f x s)) (fieldDeriv X u (f x t)) t := by
  have hode : HasDerivAt (fun s => f x s) (X (f x t)) t := hf.2 x t
  have hfd : HasFDerivAt u (fderiv ℝ u (f x t)) (f x t) := (hu (f x t)).hasFDerivAt
  have h := hfd.comp_hasDerivAt t hode
  simpa [fieldDeriv, Function.comp_def] using h

theorem flow_hasDerivAt_zero (X : V → V) (f : V → ℝ → V) (hf : IsFlow X f)
    (u : V → ℂ) (hu : Differentiable ℝ u) (x : V) :
    HasDerivAt (fun s => u (f x s)) (fieldDeriv X u x) 0 := by
  simpa [hf.1 x] using flow_hasDerivAt X f hf u hu x 0

noncomputable def constFlow (c : V) : V → ℝ → V := fun x t => x + t • c

lemma isFlow_constFlow (c : V) : IsFlow (fun _ => c) (constFlow c) := by
  refine ⟨fun x => by simp [constFlow], fun x t => ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => s • c) c t := by
    have h0 := (hasDerivAt_id t).smul_const c
    simpa using h0
  have h2 : HasDerivAt (fun s : ℝ => x + s • c) c t := h1.const_add x
  simpa [constFlow] using h2

noncomputable def translate (a : V) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.compSubConstCLM ℂ (-a)

lemma translate_apply (a : V) (u : 𝓢(V, ℂ)) (x : V) : translate a u x = u (x + a) := by
  rw [translate, SchwartzMap.compSubConstCLM_apply]
  congr 1
  abel

lemma translate_zero : translate (0 : V) (u : 𝓢(V, ℂ)) = u := by
  ext x
  simp [translate_apply]

lemma translate_add (a b : V) (u : 𝓢(V, ℂ)) :
    translate a (translate b u) = translate (a + b) u := by
  ext x
  simp only [translate_apply]
  congr 1
  abel

theorem translate_hasDerivAt (c : V) (u : 𝓢(V, ℂ)) (x : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => translate (s • c) u x)
      (fieldDeriv (fun _ => c) u (x + t • c)) t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • c) c t := by
    have h0 : HasDerivAt (fun s : ℝ => s • c) c t := by
      have h1' := (hasDerivAt_id t).smul_const c
      simpa using h1'
    have := h0.const_add x
    simpa using this
  have hfd : HasFDerivAt (⇑u) (fderiv ℝ (⇑u) (x + t • c)) (x + t • c) :=
    u.differentiableAt.hasFDerivAt
  have h := hfd.comp_hasDerivAt t h1
  have hfun : (fun s : ℝ => translate (s • c) u x) = fun s : ℝ => u (x + s • c) := by
    funext s
    rw [translate_apply]
  rw [hfun]
  have hrhs : fieldDeriv (fun _ => c) u (x + t • c) = fderiv ℝ (⇑u) (x + t • c) c := rfl
  rw [hrhs]
  simpa [Function.comp_def] using h

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def mulSchwartz (f g : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ f g

lemma mulSchwartz_apply (f g : 𝓢(V, ℂ)) (x : V) : mulSchwartz f g x = f x * g x := by
  rw [mulSchwartz, SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth]
  rfl

lemma mulSchwartz_comm (f g : 𝓢(V, ℂ)) : mulSchwartz f g = mulSchwartz g f := by
  ext x
  rw [mulSchwartz_apply, mulSchwartz_apply, mul_comm]

theorem lineDerivOp_mulSchwartz (v : V) (f g : 𝓢(V, ℂ)) :
    ∂_{v} (mulSchwartz f g) = mulSchwartz (∂_{v} f) g + mulSchwartz f (∂_{v} g) := by
  have hfg : (⇑(mulSchwartz f g)) = (⇑f * ⇑g) := by
    funext y
    exact mulSchwartz_apply f g y
  ext x
  rw [lineDerivOp_apply_eq_fderiv, hfg, fderiv_mul f.differentiableAt g.differentiableAt]
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  change f x * (fderiv ℝ (⇑g) x) v + g x * (fderiv ℝ (⇑f) x) v =
    mulSchwartz (∂_{v} f) g x + mulSchwartz f (∂_{v} g) x
  rw [mulSchwartz_apply, mulSchwartz_apply, lineDerivOp_apply_eq_fderiv,
    lineDerivOp_apply_eq_fderiv]
  ring

noncomputable def realMul (a : 𝓢(V, ℝ)) (g : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ (⇑a) g

lemma realMul_apply (a : 𝓢(V, ℝ)) (g : 𝓢(V, ℂ)) (x : V) :
    realMul a g x = (a x : ℂ) * g x := by
  rw [realMul, SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth]
  rw [Complex.real_smul]

lemma fderiv_ofReal_apply (a : V → ℝ) {x : V} (ha : DifferentiableAt ℝ a x) (v : V) :
    fderiv ℝ (fun y => (a y : ℂ)) x v = ((fderiv ℝ a x) v : ℂ) := by
  have h : HasFDerivAt (fun y => (a y : ℂ))
      ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (fderiv ℝ a x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem lineDerivOp_realMul (v : V) (a : 𝓢(V, ℝ)) (g : 𝓢(V, ℂ)) :
    ∂_{v} (realMul a g) = realMul (∂_{v} a) g + realMul a (∂_{v} g) := by
  have hfg : (⇑(realMul a g)) = (fun y => (a y : ℂ)) * ⇑g := by
    funext y
    rw [realMul_apply]
    rfl
  ext x
  rw [lineDerivOp_apply_eq_fderiv, hfg]
  rw [fderiv_mul]
  · rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [fderiv_ofReal_apply a a.differentiableAt]
    change ↑(a x) * (fderiv ℝ (⇑g) x) v + g x * ↑((fderiv ℝ (⇑a) x) v) =
      realMul (∂_{v} a) g x + realMul a (∂_{v} g) x
    rw [realMul_apply, realMul_apply, lineDerivOp_apply_eq_fderiv,
      lineDerivOp_apply_eq_fderiv]
    ring
  · exact Complex.ofRealCLM.differentiableAt.comp x a.differentiableAt
  · exact g.differentiableAt

theorem realMul_self_adjoint (a : 𝓢(V, ℝ)) (f g : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (realMul a f x) (g x)) =
      ∫ x, inner ℂ (f x) (realMul a g x) := by
  apply integral_congr_ae
  filter_upwards with x
  rw [realMul_apply, realMul_apply, inner_mul_left, inner_mul_right, Complex.conj_ofReal]

theorem realMul_deriv_adjoint (a : 𝓢(V, ℝ)) (v : V) (f g : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (realMul a (∂_{v} f) x) (g x)) =
      -(∫ x, (inner ℂ (f x) (realMul (∂_{v} a) g x) +
        inner ℂ (f x) (realMul a (∂_{v} g) x))) := by
  calc (∫ x, inner ℂ (realMul a (∂_{v} f) x) (g x))
      = ∫ x, inner ℂ ((∂_{v} f) x) (realMul a g x) :=
        realMul_self_adjoint a (∂_{v} f) g
    _ = -(∫ x, inner ℂ (f x) ((∂_{v} (realMul a g)) x)) :=
        lineDerivOp_skew_adjoint f (realMul a g) v
    _ = -(∫ x, inner ℂ (f x) ((realMul (∂_{v} a) g + realMul a (∂_{v} g)) x)) := by
        rw [lineDerivOp_realMul]
    _ = -(∫ x, (inner ℂ (f x) (realMul (∂_{v} a) g x) +
          inner ℂ (f x) (realMul a (∂_{v} g) x))) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        rw [show (realMul (∂_{v} a) g + realMul a (∂_{v} g)) x =
          realMul (∂_{v} a) g x + realMul a (∂_{v} g) x from rfl]
        rw [inner_add_right]

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma schwartz_bounded (f : 𝓢(V, ℂ)) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 f, fun x => ?_⟩
  have := SchwartzMap.norm_iteratedFDeriv_le_seminorm (𝕜 := ℝ) f 0 x
  simpa using this

lemma integrable_inner_schwartz (f g : 𝓢(V, ℂ)) :
    Integrable (fun x => inner ℂ (f x) (g x)) := by
  obtain ⟨C, hC⟩ := schwartz_bounded f
  have hg : Integrable (fun x => C * ‖g x‖) := g.integrable.norm.const_mul C
  have hmeas : AEStronglyMeasurable (fun x => inner ℂ (f x) (g x)) :=
    (continuous_inner.comp (f.continuous.prodMk g.continuous)).aestronglyMeasurable
  refine hg.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  calc ‖inner ℂ (f x) (g x)‖ ≤ ‖f x‖ * ‖g x‖ := norm_inner_le_norm _ _
    _ ≤ C * ‖g x‖ :=
        mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

section Sum

variable {r : ℕ}

noncomputable def sumField (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V)
    (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  ∑ i : Fin r, realMul (a i) (∂_{v i} f)

noncomputable def divCoeff (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) : 𝓢(V, ℝ) :=
  ∑ i : Fin r, ∂_{v i} (a i)

lemma sumField_apply (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f : 𝓢(V, ℂ)) (x : V) :
    sumField a v f x = ∑ i : Fin r, realMul (a i) (∂_{v i} f) x := by
  rw [sumField, sum_apply]

lemma realMul_divCoeff (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (g : 𝓢(V, ℂ)) (x : V) :
    realMul (divCoeff a v) g x = ∑ i : Fin r, realMul (∂_{v i} (a i)) g x := by
  rw [realMul_apply]
  rw [show (divCoeff a v : V → ℝ) x = ∑ i : Fin r, (∂_{v i} (a i)) x by
    rw [divCoeff, sum_apply]]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (realMul_apply (∂_{v i} (a i)) g x).symm

theorem sumField_adjoint (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f g : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (sumField a v f x) (g x)) =
      -(∫ x, inner ℂ (f x)
        ((sumField a v g + realMul (divCoeff a v) g) x)) := by
  
  have hL : (∫ x, inner ℂ (sumField a v f x) (g x)) =
      ∑ i : Fin r, (∫ x, inner ℂ (realMul (a i) (∂_{v i} f) x) (g x)) := by
    rw [show (fun x => inner ℂ (sumField a v f x) (g x)) =
        fun x => ∑ i : Fin r, inner ℂ (realMul (a i) (∂_{v i} f) x) (g x) by
      funext x
      rw [sumField_apply, sum_inner]]
    rw [integral_finset_sum]
    intro i _
    exact integrable_inner_schwartz (realMul (a i) (∂_{v i} f)) g
  
  have hcomp : ∀ i : Fin r,
      (∫ x, inner ℂ (realMul (a i) (∂_{v i} f) x) (g x)) =
        -(∫ x, (inner ℂ (f x) (realMul (∂_{v i} (a i)) g x) +
          inner ℂ (f x) (realMul (a i) (∂_{v i} g) x))) :=
    fun i => realMul_deriv_adjoint (a i) (v i) f g
  
  have hR : (∫ x, inner ℂ (f x) ((sumField a v g + realMul (divCoeff a v) g) x)) =
      ∑ i : Fin r, (∫ x, (inner ℂ (f x) (realMul (∂_{v i} (a i)) g x) +
        inner ℂ (f x) (realMul (a i) (∂_{v i} g) x))) := by
    rw [show (fun x => inner ℂ (f x) ((sumField a v g + realMul (divCoeff a v) g) x)) =
        fun x => ∑ i : Fin r, (inner ℂ (f x) (realMul (∂_{v i} (a i)) g x) +
          inner ℂ (f x) (realMul (a i) (∂_{v i} g) x)) by
      funext x
      rw [show (sumField a v g + realMul (divCoeff a v) g) x =
          sumField a v g x + realMul (divCoeff a v) g x from rfl]
      rw [inner_add_right, sumField_apply, inner_sum, realMul_divCoeff, inner_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring]
    rw [integral_finset_sum]
    intro i _
    exact (integrable_inner_schwartz f (realMul (∂_{v i} (a i)) g)).add
      (integrable_inner_schwartz f (realMul (a i) (∂_{v i} g)))
  calc (∫ x, inner ℂ (sumField a v f x) (g x))
      = ∑ i : Fin r, (∫ x, inner ℂ (realMul (a i) (∂_{v i} f) x) (g x)) := hL
    _ = ∑ i : Fin r, -(∫ x, (inner ℂ (f x) (realMul (∂_{v i} (a i)) g x) +
          inner ℂ (f x) (realMul (a i) (∂_{v i} g) x))) :=
        Finset.sum_congr rfl fun i _ => hcomp i
    _ = -(∑ i : Fin r, (∫ x, (inner ℂ (f x) (realMul (∂_{v i} (a i)) g x) +
          inner ℂ (f x) (realMul (a i) (∂_{v i} g) x)))) := by
        rw [Finset.sum_neg_distrib]
    _ = -(∫ x, inner ℂ (f x) ((sumField a v g + realMul (divCoeff a v) g) x)) := by
        rw [hR]

end Sum

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma integral_conj_of_integrable {f : V → ℂ} (hf : Integrable f) :
    (starRingEnd ℂ) (∫ x, f x) = ∫ x, (starRingEnd ℂ) (f x) := by
  have h := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
    (Complex.conjCLE : ℂ →L[ℝ] ℂ) hf
  simpa using h.symm

lemma integral_re_of_integrable {f : V → ℂ} (hf : Integrable f) :
    (∫ x, (f x).re) = (∫ x, f x).re := by
  have h := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
    (Complex.reCLM : ℂ →L[ℝ] ℝ) hf
  simpa using h

section Sum

variable {r : ℕ}

theorem sumField_adjoint' (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f g : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (f x) (sumField a v g x)) =
      -(∫ x, (inner ℂ (sumField a v f x) (g x) +
        inner ℂ (realMul (divCoeff a v) f x) (g x))) := by
  have hI1 : Integrable (fun x => inner ℂ (sumField a v g x) (f x)) :=
    integrable_inner_schwartz (sumField a v g) f
  have hI2 : Integrable (fun x => inner ℂ (g x)
      ((sumField a v f + realMul (divCoeff a v) f) x)) :=
    integrable_inner_schwartz g (sumField a v f + realMul (divCoeff a v) f)
  calc (∫ x, inner ℂ (f x) (sumField a v g x))
      = (starRingEnd ℂ) (∫ x, inner ℂ (sumField a v g x) (f x)) := by
        rw [integral_conj_of_integrable hI1]
        apply integral_congr_ae
        filter_upwards with x
        rw [inner_conj_symm]
    _ = (starRingEnd ℂ) (-(∫ x, inner ℂ (g x)
          ((sumField a v f + realMul (divCoeff a v) f) x))) := by
        rw [sumField_adjoint]
    _ = -((starRingEnd ℂ) (∫ x, inner ℂ (g x)
          ((sumField a v f + realMul (divCoeff a v) f) x))) := by
        rw [map_neg]
    _ = -(∫ x, (starRingEnd ℂ) (inner ℂ (g x)
          ((sumField a v f + realMul (divCoeff a v) f) x))) := by
        rw [integral_conj_of_integrable hI2]
    _ = -(∫ x, inner ℂ
          ((sumField a v f + realMul (divCoeff a v) f) x) (g x)) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        rw [inner_conj_symm]
    _ = -(∫ x, (inner ℂ (sumField a v f x) (g x) +
          inner ℂ (realMul (divCoeff a v) f x) (g x))) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with x
        rw [show (sumField a v f + realMul (divCoeff a v) f) x =
          sumField a v f x + realMul (divCoeff a v) f x from rfl, inner_add_left]

theorem sumField_secondOrder (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (f x) (sumField a v (sumField a v f) x)) =
      -(∫ x, (inner ℂ (sumField a v f x) (sumField a v f x) +
        inner ℂ (realMul (divCoeff a v) f x) (sumField a v f x))) :=
  sumField_adjoint' a v f (sumField a v f)

theorem sumField_secondOrder_re (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f : 𝓢(V, ℂ)) :
    (∫ x, (inner ℂ (f x) (sumField a v (sumField a v f) x)).re) =
      -(∫ x, ‖sumField a v f x‖ ^ 2) -
        ∫ x, (inner ℂ (realMul (divCoeff a v) f x) (sumField a v f x)).re := by
  have hI1 : Integrable (fun x => inner ℂ (f x) (sumField a v (sumField a v f) x)) :=
    integrable_inner_schwartz f (sumField a v (sumField a v f))
  have hIA : Integrable (fun x => inner ℂ (sumField a v f x) (sumField a v f x)) :=
    integrable_inner_schwartz (sumField a v f) (sumField a v f)
  have hIB : Integrable (fun x => inner ℂ (realMul (divCoeff a v) f x) (sumField a v f x)) :=
    integrable_inner_schwartz (realMul (divCoeff a v) f) (sumField a v f)
  have h1 : (∫ x, inner ℂ (f x) (sumField a v (sumField a v f) x)).re =
      -((∫ x, inner ℂ (sumField a v f x) (sumField a v f x)).re +
        (∫ x, inner ℂ (realMul (divCoeff a v) f x) (sumField a v f x)).re) := by
    rw [sumField_secondOrder]
    rw [Complex.neg_re]
    rw [integral_add hIA hIB, Complex.add_re]
  have hA : (∫ x, inner ℂ (sumField a v f x) (sumField a v f x)).re =
      ∫ x, ‖sumField a v f x‖ ^ 2 := by
    rw [← integral_re_of_integrable hIA]
    apply integral_congr_ae
    filter_upwards with x
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (sumField a v f x)).symm
  have hB : (∫ x, inner ℂ (realMul (divCoeff a v) f x) (sumField a v f x)).re =
      ∫ x, (inner ℂ (realMul (divCoeff a v) f x) (sumField a v f x)).re :=
    (integral_re_of_integrable hIB).symm
  rw [integral_re_of_integrable hI1, h1, hA, hB]
  ring

theorem sumField_firstOrder_two_re (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f : 𝓢(V, ℂ)) :
    2 * (∫ x, (inner ℂ (f x) (sumField a v f x)).re) =
      -(∫ x, (divCoeff a v x : ℝ) * ‖f x‖ ^ 2) := by
  have h := sumField_adjoint' a v f f
  have hI1 : Integrable (fun x => inner ℂ (f x) (sumField a v f x)) :=
    integrable_inner_schwartz f (sumField a v f)
  have hI2 : Integrable (fun x => inner ℂ (sumField a v f x) (f x)) :=
    integrable_inner_schwartz (sumField a v f) f
  have hI3 : Integrable (fun x => inner ℂ (realMul (divCoeff a v) f x) (f x)) :=
    integrable_inner_schwartz (realMul (divCoeff a v) f) f
  set S : ℝ := (∫ x, inner ℂ (f x) (sumField a v f x)).re with hSdef
  have hS : S = ∫ x, (inner ℂ (f x) (sumField a v f x)).re := by
    rw [hSdef]
    exact (integral_re_of_integrable hI1).symm
  rw [← hS]
  have h1 : S = -((∫ x, inner ℂ (sumField a v f x) (f x)).re +
      (∫ x, inner ℂ (realMul (divCoeff a v) f x) (f x)).re) := by
    rw [hSdef]
    rw [h]
    rw [Complex.neg_re]
    rw [integral_add hI2 hI3, Complex.add_re]
  have hA : (∫ x, inner ℂ (sumField a v f x) (f x)).re = S := by
    have h1 : (∫ x, inner ℂ (sumField a v f x) (f x)).re =
        ∫ x, (inner ℂ (sumField a v f x) (f x)).re :=
      (integral_re_of_integrable hI2).symm
    rw [h1]
    have h2 : (∫ x, (inner ℂ (sumField a v f x) (f x)).re) =
        ∫ x, (inner ℂ (f x) (sumField a v f x)).re := by
      apply integral_congr_ae
      filter_upwards with x
      have h := inner_conj_symm (𝕜 := ℂ) (E := ℂ) (x := (sumField a v f) x) (y := f x)
      have h2 := congrArg Complex.re h
      simpa using h2.symm
    rw [h2, hS]
  have hB : (∫ x, inner ℂ (realMul (divCoeff a v) f x) (f x)).re =
      ∫ x, (divCoeff a v x : ℝ) * ‖f x‖ ^ 2 := by
    rw [← integral_re_of_integrable hI3]
    apply integral_congr_ae
    filter_upwards with x
    rw [realMul_apply, inner_mul_left, Complex.conj_ofReal, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [show (inner ℂ (f x) (f x)).re = ‖f x‖ ^ 2 from
      (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm]
    ring
  have h2 : S = -(S + ∫ x, (divCoeff a v x : ℝ) * ‖f x‖ ^ 2) := by
    linarith [h1, hA, hB]
  linarith [h2]

end Sum

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv
set_option maxHeartbeats 800000
namespace Hormander
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def ofRealSchwartz (χ : 𝓢(V, ℝ)) : 𝓢(V, ℂ) :=
  χ.postcompCLM (𝕜 := ℝ) (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
lemma ofRealSchwartz_apply (χ : 𝓢(V, ℝ)) (x : V) : ofRealSchwartz χ x = (χ x : ℂ) := by
  rw [ofRealSchwartz, SchwartzMap.postcompCLM_apply]; rfl
noncomputable def realMulReal (a b : 𝓢(V, ℝ)) : 𝓢(V, ℝ) :=
  SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℝ (⇑a) b
lemma realMulReal_apply (a b : 𝓢(V, ℝ)) (x : V) : realMulReal a b x = a x * b x := by
  rw [realMulReal, SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth]; rfl
lemma realMul_add_right (a : 𝓢(V, ℝ)) (g h : 𝓢(V, ℂ)) :
    realMul a (g + h) = realMul a g + realMul a h := by
  ext x
  rw [realMul_apply]
  rw [show (realMul a g + realMul a h) x = realMul a g x + realMul a h x from rfl]
  rw [show (g + h) x = g x + h x from rfl, realMul_apply, realMul_apply, mul_add]
lemma realMul_sum_right {n : ℕ} (a : 𝓢(V, ℝ)) (G : Fin n → 𝓢(V, ℂ)) :
    realMul a (∑ i : Fin n, G i) = ∑ i : Fin n, realMul a (G i) := by
  ext x
  rw [realMul_apply, sum_apply, sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [realMul_apply]
lemma realMul_assoc (a b : 𝓢(V, ℝ)) (g : 𝓢(V, ℂ)) :
    realMul a (realMul b g) = realMul (realMulReal a b) g := by
  ext x
  rw [realMul_apply, realMul_apply, realMul_apply, realMulReal_apply]
  push_cast
  ring
lemma realMul_sum_left {n : ℕ} (C : Fin n → 𝓢(V, ℝ)) (g : 𝓢(V, ℂ)) :
    realMul (∑ i : Fin n, C i) g = ∑ i : Fin n, realMul (C i) g := by
  ext x
  rw [realMul_apply, sum_apply, sum_apply]
  rw [show ((∑ i : Fin n, (C i) x : ℝ) : ℂ) = ∑ i : Fin n, (((C i) x : ℝ) : ℂ) from
    map_sum (algebraMap ℝ ℂ) (fun i => (C i) x) Finset.univ]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [realMul_apply]
lemma realMul_realMul_comm (a c : 𝓢(V, ℝ)) (g : 𝓢(V, ℂ)) :
    realMul a (realMul c g) = realMul c (realMul a g) := by
  ext x
  rw [realMul_apply, realMul_apply, realMul_apply, realMul_apply]
  push_cast
  ring

section Sum
variable {r : ℕ}
noncomputable def sumFieldReal (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (χ : 𝓢(V, ℝ)) : 𝓢(V, ℝ) :=
  ∑ i : Fin r, realMulReal (a i) (∂_{v i} χ)

theorem sumField_realMul (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (χ : 𝓢(V, ℝ)) (f : 𝓢(V, ℂ)) :
    sumField a v (realMul χ f) =
      realMul (sumFieldReal a v χ) f + realMul χ (sumField a v f) := by
  rw [sumField, sumField]
  
  have hterm : ∀ i : Fin r, realMul (a i) (∂_{v i} (realMul χ f)) =
      realMul (a i) (realMul (∂_{v i} χ) f) + realMul (a i) (realMul χ (∂_{v i} f)) := by
    intro i
    rw [lineDerivOp_realMul, realMul_add_right]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [Finset.sum_add_distrib]
  rw [sumFieldReal]
  
  rw [show (∑ i : Fin r, realMul (a i) (realMul χ (∂_{v i} f))) =
      ∑ i : Fin r, realMul χ (realMul (a i) (∂_{v i} f)) from
    Finset.sum_congr rfl fun i _ => realMul_realMul_comm (a i) χ (∂_{v i} f)]
  rw [← realMul_sum_right]
  
  rw [show (∑ i : Fin r, realMul (a i) (realMul (∂_{v i} χ) f)) =
      ∑ i : Fin r, realMul (realMulReal (a i) (∂_{v i} χ)) f from
    Finset.sum_congr rfl fun i _ => realMul_assoc (a i) (∂_{v i} χ) f]
  rw [← realMul_sum_left]

end Sum

lemma inner_realMul_right_re (c : 𝓢(V, ℝ)) (f g : 𝓢(V, ℂ)) (x : V) :
    (inner ℂ (f x) (realMul c g x)).re = c x * (inner ℂ (f x) (g x)).re := by
  rw [realMul_apply, inner_mul_right]
  simp [Complex.mul_re]

lemma inner_realMul_left_re (c : 𝓢(V, ℝ)) (f g : 𝓢(V, ℂ)) (x : V) :
    (inner ℂ (realMul c f x) (g x)).re = c x * (inner ℂ (f x) (g x)).re := by
  rw [realMul_apply, inner_mul_left, Complex.conj_ofReal]
  simp [Complex.mul_re]

lemma inner_realMul_self_re (c : 𝓢(V, ℝ)) (f : 𝓢(V, ℂ)) (x : V) :
    (inner ℂ (f x) (realMul c f x)).re = c x * ‖f x‖ ^ 2 := by
  rw [inner_realMul_right_re]
  rw [show (inner ℂ (f x) (f x)).re = ‖f x‖ ^ 2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm]

lemma integrable_norm_sq_schwartz (f : 𝓢(V, ℂ)) : Integrable (fun x => ‖f x‖ ^ 2) := by
  have h := (integrable_inner_schwartz f f).re
  refine h.congr ?_
  filter_upwards with x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

lemma schwartz_bounded_real (c : 𝓢(V, ℝ)) : ∃ M : ℝ, ∀ x, ‖c x‖ ≤ M := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 c, fun x => ?_⟩
  have := SchwartzMap.norm_iteratedFDeriv_le_seminorm (𝕜 := ℝ) c 0 x
  simpa using this

lemma integrable_realMul_normSq (c : 𝓢(V, ℝ)) (f : 𝓢(V, ℂ)) :
    Integrable (fun x => c x * ‖f x‖ ^ 2) := by
  obtain ⟨M, hM⟩ := schwartz_bounded_real c
  have h := (integrable_norm_sq_schwartz f).bdd_mul
    (c.continuous.aestronglyMeasurable) (Filter.Eventually.of_forall hM)
  simpa [mul_comm] using h

theorem crossTerm_identity (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f : 𝓢(V, ℂ)) :
    2 * (∫ x, (divCoeff a v x) * (inner ℂ (f x) (sumField a v f x)).re) =
      -(∫ x, ((sumFieldReal a v (divCoeff a v) x) + (divCoeff a v x) ^ 2) *
        ‖f x‖ ^ 2) := by
  have h := sumField_adjoint' a v f (realMul (divCoeff a v) f)
  have hI1 : Integrable (fun x => inner ℂ (f x)
      (sumField a v (realMul (divCoeff a v) f) x)) :=
    integrable_inner_schwartz f (sumField a v (realMul (divCoeff a v) f))
  have hI2 : Integrable (fun x => inner ℂ (sumField a v f x)
      (realMul (divCoeff a v) f x)) :=
    integrable_inner_schwartz (sumField a v f) (realMul (divCoeff a v) f)
  have hI3 : Integrable (fun x => inner ℂ (realMul (divCoeff a v) f x)
      (realMul (divCoeff a v) f x)) :=
    integrable_inner_schwartz (realMul (divCoeff a v) f) (realMul (divCoeff a v) f)
  have hI4 : Integrable (fun x => inner ℂ (f x) (sumField a v f x)) :=
    integrable_inner_schwartz f (sumField a v f)
  have hA : Integrable (fun x => (sumFieldReal a v (divCoeff a v) x) * ‖f x‖ ^ 2) :=
    integrable_realMul_normSq _ f
  have hB : Integrable (fun x => (divCoeff a v x) *
      (inner ℂ (f x) (sumField a v f x)).re) := by
    obtain ⟨M, hM⟩ := schwartz_bounded_real (divCoeff a v)
    exact (hI4.re).bdd_mul (divCoeff a v |>.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall hM)
  
  have hL : (∫ x, (inner ℂ (f x)
        (sumField a v (realMul (divCoeff a v) f) x)).re) =
      ∫ x, ((sumFieldReal a v (divCoeff a v) x) * ‖f x‖ ^ 2 +
        (divCoeff a v x) * (inner ℂ (f x) (sumField a v f x)).re) := by
    apply integral_congr_ae
    filter_upwards with x
    have hstep : sumField a v (realMul (divCoeff a v) f) x =
        (realMul (sumFieldReal a v (divCoeff a v)) f +
          realMul (divCoeff a v) (sumField a v f)) x := by
      rw [sumField_realMul]
    rw [hstep]
    rw [show (realMul (sumFieldReal a v (divCoeff a v)) f +
        realMul (divCoeff a v) (sumField a v f)) x =
        realMul (sumFieldReal a v (divCoeff a v)) f x +
        realMul (divCoeff a v) (sumField a v f) x from rfl]
    rw [inner_add_right, Complex.add_re, inner_realMul_right_re, inner_realMul_right_re]
    rw [show (inner ℂ (f x) (f x)).re = ‖f x‖ ^ 2 from
      (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm]
  
  have hR : (∫ x, (inner ℂ (sumField a v f x)
        (realMul (divCoeff a v) f x)).re) =
      ∫ x, (divCoeff a v x) * (inner ℂ (f x) (sumField a v f x)).re := by
    apply integral_congr_ae
    filter_upwards with x
    rw [inner_realMul_right_re]
    rw [show (inner ℂ (sumField a v f x) (f x)).re =
      (inner ℂ (f x) (sumField a v f x)).re from
      (inner_re_symm (𝕜 := ℂ) (E := ℂ) (f x) ((sumField a v f) x)).symm]
  
  have hR2 : (∫ x, (inner ℂ (realMul (divCoeff a v) f x)
        (realMul (divCoeff a v) f x)).re) =
      ∫ x, (divCoeff a v x) ^ 2 * ‖f x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards with x
    rw [inner_realMul_left_re]
    rw [inner_realMul_self_re]
    ring
  
  have hre : (∫ x, (inner ℂ (f x)
        (sumField a v (realMul (divCoeff a v) f) x)).re) =
      -((∫ x, (inner ℂ (sumField a v f x)
        (realMul (divCoeff a v) f x)).re) +
        (∫ x, (inner ℂ (realMul (divCoeff a v) f x)
          (realMul (divCoeff a v) f x)).re)) := by
    have hc := congrArg Complex.re h
    have h1 : (∫ x, inner ℂ (f x)
        (sumField a v (realMul (divCoeff a v) f) x)).re =
        ∫ x, (inner ℂ (f x)
          (sumField a v (realMul (divCoeff a v) f) x)).re :=
      (integral_re_of_integrable hI1).symm
    have h2 : (∫ x, inner ℂ (sumField a v f x)
        (realMul (divCoeff a v) f x)).re =
        ∫ x, (inner ℂ (sumField a v f x)
          (realMul (divCoeff a v) f x)).re :=
      (integral_re_of_integrable hI2).symm
    have h3 : (∫ x, inner ℂ (realMul (divCoeff a v) f x)
        (realMul (divCoeff a v) f x)).re =
        ∫ x, (inner ℂ (realMul (divCoeff a v) f x)
          (realMul (divCoeff a v) f x)).re :=
      (integral_re_of_integrable hI3).symm
    rw [Complex.neg_re, integral_add hI2 hI3, Complex.add_re] at hc
    rw [← h1, ← h2, ← h3]
    exact hc
  rw [hL, hR, hR2] at hre
  
  have hsplit1 : (∫ x, ((sumFieldReal a v (divCoeff a v) x) * ‖f x‖ ^ 2 +
        (divCoeff a v x) * (inner ℂ (f x) (sumField a v f x)).re)) =
      (∫ x, (sumFieldReal a v (divCoeff a v) x) * ‖f x‖ ^ 2) +
      ∫ x, (divCoeff a v x) * (inner ℂ (f x) (sumField a v f x)).re :=
    integral_add hA hB
  have hD2 : Integrable (fun x => (divCoeff a v x) ^ 2 * ‖f x‖ ^ 2) := by
    obtain ⟨M, hM⟩ := schwartz_bounded_real (divCoeff a v)
    refine (integrable_norm_sq_schwartz f).bdd_mul (c := M ^ 2) ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · exact ((divCoeff a v).continuous.pow 2).aestronglyMeasurable
    · have h1 : ‖divCoeff a v x‖ ≤ M := hM x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc (divCoeff a v x) ^ 2 = ‖divCoeff a v x‖ ^ 2 := by
            rw [Real.norm_eq_abs, sq_abs]
        _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsplit2 : (∫ x, ((sumFieldReal a v (divCoeff a v) x) + (divCoeff a v x) ^ 2) *
        ‖f x‖ ^ 2) =
      (∫ x, (sumFieldReal a v (divCoeff a v) x) * ‖f x‖ ^ 2) +
      ∫ x, (divCoeff a v x) ^ 2 * ‖f x‖ ^ 2 := by
    have hfun : (fun x => ((sumFieldReal a v (divCoeff a v) x) + (divCoeff a v x) ^ 2) *
        ‖f x‖ ^ 2) = fun x => (sumFieldReal a v (divCoeff a v) x) * ‖f x‖ ^ 2 +
        (divCoeff a v x) ^ 2 * ‖f x‖ ^ 2 := by
      funext x
      ring
    rw [hfun]
    exact integral_add hA hD2
  rw [hsplit1] at hre
  rw [hsplit2]
  linarith [hre]

section AuxEstimates

section Sum
variable {r : ℕ}

theorem neg_re_secondOrder (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f : 𝓢(V, ℂ)) :
    -((∫ x, inner ℂ (f x) (sumField a v (sumField a v f) x)).re) =
      (∫ x, ‖sumField a v f x‖ ^ 2) -
        (1 / 2) * (∫ x, ((sumFieldReal a v (divCoeff a v) x) +
          (divCoeff a v x) ^ 2) * ‖f x‖ ^ 2) := by
  have hB : Integrable (fun x => inner ℂ (f x) (sumField a v (sumField a v f) x)) :=
    integrable_inner_schwartz f (sumField a v (sumField a v f))
  have hC : Integrable (fun x => inner ℂ (realMul (divCoeff a v) f x) (sumField a v f x)) :=
    integrable_inner_schwartz (realMul (divCoeff a v) f) (sumField a v f)
  
  have h2 := sumField_secondOrder_re a v f
  have hS : (∫ x, (inner ℂ (realMul (divCoeff a v) f x) (sumField a v f x)).re)
      = ∫ x, (divCoeff a v x) * (inner ℂ (f x) (sumField a v f x)).re := by
    apply integral_congr_ae
    filter_upwards with x
    rw [inner_realMul_left_re]
  have hc := crossTerm_identity a v f
  have hre : (∫ x, inner ℂ (f x) (sumField a v (sumField a v f) x)).re =
      ∫ x, (inner ℂ (f x) (sumField a v (sumField a v f) x)).re :=
    (integral_re_of_integrable hB).symm
  rw [hre, h2, hS]
  linarith [hc]

end Sum

lemma integral_le_bound (c : 𝓢(V, ℝ)) (f : 𝓢(V, ℂ)) {M : ℝ}
    (hM : ∀ x, c x ≤ M) :
    (∫ x, c x * ‖f x‖ ^ 2) ≤ M * ∫ x, ‖f x‖ ^ 2 := by
  rw [show M * ∫ x, ‖f x‖ ^ 2 = ∫ x, M * ‖f x‖ ^ 2 from
    (integral_const_mul M (fun x => ‖f x‖ ^ 2)).symm]
  exact integral_mono (integrable_realMul_normSq c f)
    ((integrable_norm_sq_schwartz f).const_mul M)
    (fun x => mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _))

lemma integral_lower_bound (c : 𝓢(V, ℝ)) (f : 𝓢(V, ℂ)) {M : ℝ}
    (hM : ∀ x, -M ≤ c x) :
    -(M * ∫ x, ‖f x‖ ^ 2) ≤ ∫ x, c x * ‖f x‖ ^ 2 := by
  rw [show -(M * ∫ x, ‖f x‖ ^ 2) = ∫ x, (-M) * ‖f x‖ ^ 2 from ?_]
  · exact integral_mono ((integrable_norm_sq_schwartz f).const_mul (-M))
      (integrable_realMul_normSq c f)
      (fun x => mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _))
  · rw [show ∫ x, (-M) * ‖f x‖ ^ 2 = (-M) * ∫ x, ‖f x‖ ^ 2 from
      integral_const_mul (-M) _]
    ring

section Sum
variable {r : ℕ}

lemma bounded_dIntegrand (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) :
    ∃ M : ℝ, ∀ x, (sumFieldReal a v (divCoeff a v) x) + (divCoeff a v x) ^ 2 ≤ M := by
  obtain ⟨M1, hM1⟩ := schwartz_bounded_real (sumFieldReal a v (divCoeff a v))
  obtain ⟨M2, hM2⟩ := schwartz_bounded_real (divCoeff a v)
  refine ⟨M1 + M2 ^ 2, fun x => ?_⟩
  have h1 : sumFieldReal a v (divCoeff a v) x ≤ M1 := by
    have h := hM1 x
    rw [Real.norm_eq_abs] at h
    exact le_trans (le_abs_self _) h
  have h2 : (divCoeff a v x) ^ 2 ≤ M2 ^ 2 := by
    have h2' : |divCoeff a v x| ≤ M2 := by
      have := hM2 x
      rwa [Real.norm_eq_abs] at this
    calc (divCoeff a v x) ^ 2 = |divCoeff a v x| ^ 2 := by rw [sq_abs]
      _ ≤ M2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2' 2
  linarith

end Sum

lemma integrable_sq_mul_normSq (c : 𝓢(V, ℝ)) (f : 𝓢(V, ℂ)) :
    Integrable (fun x => (c x) ^ 2 * ‖f x‖ ^ 2) := by
  obtain ⟨M, hM⟩ := schwartz_bounded_real c
  refine (integrable_norm_sq_schwartz f).bdd_mul (c := M ^ 2) ?_
    (Filter.Eventually.of_forall fun x => ?_)
  · exact (c.continuous.pow 2).aestronglyMeasurable
  · have h1 : ‖c x‖ ≤ M := hM x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc (c x) ^ 2 = ‖c x‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2

section Sum
variable {r : ℕ}

lemma integrable_dIntegrand (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f : 𝓢(V, ℂ)) :
    Integrable (fun x => ((sumFieldReal a v (divCoeff a v) x) + (divCoeff a v x) ^ 2) *
      ‖f x‖ ^ 2) := by
  rw [show (fun x => ((sumFieldReal a v (divCoeff a v) x) + (divCoeff a v x) ^ 2) *
      ‖f x‖ ^ 2) = fun x => (sumFieldReal a v (divCoeff a v) x) * ‖f x‖ ^ 2 +
      (divCoeff a v x) ^ 2 * ‖f x‖ ^ 2 by
    funext x
    ring]
  exact (integrable_realMul_normSq _ f).add (integrable_sq_mul_normSq _ f)

lemma integral_dIntegrand_le (a : Fin r → 𝓢(V, ℝ)) (v : Fin r → V) (f : 𝓢(V, ℂ)) {M : ℝ}
    (hM : ∀ x, (sumFieldReal a v (divCoeff a v) x) + (divCoeff a v x) ^ 2 ≤ M) :
    (∫ x, ((sumFieldReal a v (divCoeff a v) x) + (divCoeff a v x) ^ 2) * ‖f x‖ ^ 2)
      ≤ M * ∫ x, ‖f x‖ ^ 2 := by
  rw [show M * ∫ x, ‖f x‖ ^ 2 = ∫ x, M * ‖f x‖ ^ 2 from
    (integral_const_mul M (fun x => ‖f x‖ ^ 2)).symm]
  exact integral_mono (integrable_dIntegrand a v f)
    ((integrable_norm_sq_schwartz f).const_mul M)
    (fun x => mul_le_mul_of_nonneg_right (hM x) (sq_nonneg _))

end Sum

end AuxEstimates

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma norm_exp_sub_one_le_of_re_zero {x : ℂ} (hx : x.re = 0) :
    ‖Complex.exp x - 1‖ ≤ 2 * ‖x‖ := by
  rcases le_total ‖x‖ 1 with h | h
  · exact Complex.norm_exp_sub_one_le h
  · have hexp : ‖Complex.exp x‖ = 1 := by
      rw [Complex.norm_exp, hx, Real.exp_zero]
    have h1 : ‖Complex.exp x - 1‖ ≤ ‖Complex.exp x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    rw [hexp] at h1
    simp only [norm_one] at h1
    linarith [norm_nonneg x]

lemma norm_fourierChar_sub_one_le (θ : ℝ) :
    ‖(Real.fourierChar θ : ℂ) - 1‖ ≤ 2 * |2 * Real.pi * θ| := by
  have hx : ((Real.fourierChar θ : ℂ)) = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) :=
    Real.fourierChar_apply θ
  rw [hx]
  have hre : (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I).re = 0 := by simp
  have hnorm : ‖((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I‖ = |2 * Real.pi * θ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have := norm_exp_sub_one_le_of_re_zero (x := ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) hre
  rwa [hnorm] at this

theorem fourier_translate (a : V) (u : 𝓢(V, ℂ)) (ξ : V) :
    (𝓕 (translate a u)) ξ = (Real.fourierChar (inner ℝ a ξ) : ℂ) * (𝓕 u) ξ := by
  have hL : (𝓕 (translate a u)) ξ
      = ∫ v, (Real.fourierChar (-(inner ℝ v ξ)) : ℂ) * u (v + a) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with v
    rw [translate_apply, Circle.smul_def, smul_eq_mul]
  have hR : (𝓕 u) ξ
      = ∫ y, (Real.fourierChar (-(inner ℝ y ξ)) : ℂ) * u y := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    apply integral_congr_ae
    filter_upwards with y
    rw [Circle.smul_def, smul_eq_mul]
  rw [hL, hR]
  have hchar : ∀ v : V, (Real.fourierChar (-(inner ℝ v ξ)) : ℂ)
      = (Real.fourierChar (inner ℝ a ξ) : ℂ) *
        (Real.fourierChar (-(inner ℝ (v + a) ξ)) : ℂ) := by
    intro v
    have harg : -(inner ℝ v ξ) = -(inner ℝ (v + a) ξ) + inner ℝ a ξ := by
      rw [inner_add_left]
      ring
    rw [harg, AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm]
  have step1 : (fun v : V => (Real.fourierChar (-(inner ℝ v ξ)) : ℂ) * u (v + a))
      = fun v => (Real.fourierChar (inner ℝ a ξ) : ℂ) *
          ((Real.fourierChar (-(inner ℝ (v + a) ξ)) : ℂ) * u (v + a)) := by
    funext v
    rw [hchar v, mul_assoc]
  rw [step1, integral_const_mul]
  congr 1
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : V => (Real.fourierChar (-(inner ℝ y ξ)) : ℂ) * u y) (-a)
  have hleft : (∫ x : V, (Real.fourierChar (-(inner ℝ (x + a) ξ)) : ℂ) * u (x + a))
      = ∫ x : V, (fun y : V => (Real.fourierChar (-(inner ℝ y ξ)) : ℂ) * u y) (x - (-a)) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [sub_neg_eq_add]
  rw [hleft, hshift]

lemma fourier_translate_sub (a : V) (u : 𝓢(V, ℂ)) (ξ : V) :
    (𝓕 (translate a u - u)) ξ =
      ((Real.fourierChar (inner ℝ a ξ) : ℂ) - 1) * (𝓕 u) ξ := by
  have hlin : (𝓕 (translate a u - u)) ξ = (𝓕 (translate a u)) ξ - (𝓕 u) ξ := by
    have h := map_sub (SchwartzMap.fourierTransformCLM ℂ (V := V) (E := ℂ))
      (translate a u) u
    have h' := congrArg (fun f : 𝓢(V, ℂ) => (f : V → ℂ) ξ) h
    simpa using h'
  rw [hlin, fourier_translate, sub_mul, one_mul]

lemma norm_derivMultiplier (r : ℝ) (z : ℂ) :
    ‖(2 * (Real.pi : ℂ) * Complex.I) * (r : ℂ) * z‖ = (2 * Real.pi * |r|) * ‖z‖ := by
  rw [show (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [norm_mul, norm_mul, norm_mul]
  rw [Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi),
    Complex.norm_real, Real.norm_eq_abs]

theorem translate_sub_L2_le (c : V) (u : 𝓢(V, ℂ)) (t : ℝ) :
    schwartzL2Norm (translate (t • c) u - u) ≤ 2 * |t| * schwartzL2Norm (∂_{c} u) := by
  set g : 𝓢(V, ℂ) := translate (t • c) u - u with hg
  set h : 𝓢(V, ℂ) := ∂_{c} u with hh
  
  have hpoint : ∀ ξ : V, ‖(𝓕 g) ξ‖ ≤ (2 * |t|) * ‖(𝓕 h) ξ‖ := by
    intro ξ
    have hg' : (𝓕 g) ξ = ((Real.fourierChar (inner ℝ (t • c) ξ) : ℂ) - 1) * (𝓕 u) ξ := by
      rw [hg]; exact fourier_translate_sub (t • c) u ξ
    have hh_norm : ‖(𝓕 h) ξ‖ = (2 * Real.pi * |inner ℝ c ξ|) * ‖(𝓕 u) ξ‖ := by
      rw [hh, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_inner c)]
      rw [norm_smul, norm_smul]
      rw [show ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi from by
        rw [show (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi)]]
      rw [Real.norm_eq_abs, real_inner_comm ξ c]
      ring
    rw [hg', hh_norm]
    rw [show inner ℝ (t • c) ξ = t * inner ℝ c ξ by rw [real_inner_smul_left]]
    have hchar := norm_fourierChar_sub_one_le (inner ℝ (t • c) ξ)
    rw [show inner ℝ (t • c) ξ = t * inner ℝ c ξ by rw [real_inner_smul_left]] at hchar
    have habs : |2 * Real.pi * (t * inner ℝ c ξ)| = 2 * Real.pi * |t| * |inner ℝ c ξ| := by
      have h2π : (0:ℝ) ≤ 2 * Real.pi := by positivity
      calc |2 * Real.pi * (t * inner ℝ c ξ)|
          = |(2 * Real.pi : ℝ)| * |t * inner ℝ c ξ| := by rw [abs_mul]
        _ = (2 * Real.pi) * |t * inner ℝ c ξ| := by rw [abs_of_nonneg h2π]
        _ = (2 * Real.pi) * (|t| * |inner ℝ c ξ|) := by rw [abs_mul]
        _ = 2 * Real.pi * |t| * |inner ℝ c ξ| := by ring
    calc ‖((Real.fourierChar (t * inner ℝ c ξ) : ℂ) - 1) * (𝓕 u) ξ‖
        = ‖(Real.fourierChar (t * inner ℝ c ξ) : ℂ) - 1‖ * ‖(𝓕 u) ξ‖ := norm_mul _ _
      _ ≤ (2 * |2 * Real.pi * (t * inner ℝ c ξ)|) * ‖(𝓕 u) ξ‖ :=
          mul_le_mul_of_nonneg_right hchar (norm_nonneg _)
      _ = (2 * |t|) * ((2 * Real.pi * |inner ℝ c ξ|) * ‖(𝓕 u) ξ‖) := by
          rw [habs]; ring

  have hsq : schwartzL2NormSq g ≤ (2 * |t|) ^ 2 * schwartzL2NormSq h := by
    unfold schwartzL2NormSq
    rw [← SchwartzMap.integral_norm_sq_fourier (f := g)]
    have hstep : (∫ ξ : V, ‖(𝓕 g) ξ‖ ^ 2)
        ≤ ∫ ξ : V, (2 * |t|) ^ 2 * ‖(𝓕 h) ξ‖ ^ 2 := by
      apply integral_mono (integrable_norm_sq_schwartz (𝓕 g))
        ((integrable_norm_sq_schwartz (𝓕 h)).const_mul ((2 * |t|) ^ 2))
      intro ξ
      change ‖(𝓕 g) ξ‖ ^ 2 ≤ (2 * |t|) ^ 2 * ‖(𝓕 h) ξ‖ ^ 2
      have h0 : 0 ≤ ‖(𝓕 g) ξ‖ := norm_nonneg _
      calc ‖(𝓕 g) ξ‖ ^ 2 ≤ (2 * |t| * ‖(𝓕 h) ξ‖) ^ 2 := pow_le_pow_left₀ h0 (hpoint ξ) 2
        _ = (2 * |t|) ^ 2 * ‖(𝓕 h) ξ‖ ^ 2 := by ring
    calc (∫ ξ : V, ‖(𝓕 g) ξ‖ ^ 2)
        ≤ ∫ ξ : V, (2 * |t|) ^ 2 * ‖(𝓕 h) ξ‖ ^ 2 := hstep
      _ = (2 * |t|) ^ 2 * ∫ ξ : V, ‖(𝓕 h) ξ‖ ^ 2 := by rw [integral_const_mul]
      _ = (2 * |t|) ^ 2 * ∫ x : V, ‖h x‖ ^ 2 := by
          rw [SchwartzMap.integral_norm_sq_fourier]

  have h1 : Real.sqrt (schwartzL2NormSq g) ≤
      Real.sqrt ((2 * |t|) ^ 2 * schwartzL2NormSq h) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (show (0:ℝ) ≤ (2 * |t|) ^ 2 from sq_nonneg _),
    Real.sqrt_sq (by positivity : (0:ℝ) ≤ 2 * |t|)] at h1
  simpa [schwartzL2Norm] using h1

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def holderRatio (c : V) (s t : ℝ) (u : 𝓢(V, ℂ)) : ℝ :=
  schwartzL2Norm (translate (t • c) u - u) / |t| ^ s

noncomputable def holderNorm (c : V) (s ε : ℝ) (u : 𝓢(V, ℂ)) : ℝ :=
  sSup { r : ℝ | ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧ r = holderRatio c s t u }

lemma schwartzL2Norm_nonneg (u : 𝓢(V, ℂ)) : 0 ≤ schwartzL2Norm u := by
  unfold schwartzL2Norm
  exact Real.sqrt_nonneg _

theorem holderRatio_le (c : V) (u : 𝓢(V, ℂ)) (s t : ℝ)
    (ht : t ≠ 0) (hs : s ≤ 1) (h1 : |t| ≤ 1) :
    holderRatio c s t u ≤ 2 * schwartzL2Norm (∂_{c} u) := by
  unfold holderRatio
  have htpos : 0 < |t| := abs_pos.mpr ht
  have hden : 0 < |t| ^ s := Real.rpow_pos_of_pos htpos s
  rw [div_le_iff₀ hden]
  have hbase : schwartzL2Norm (translate (t • c) u - u) ≤ 2 * |t| * schwartzL2Norm (∂_{c} u) :=
    translate_sub_L2_le c u t
  have hD : 0 ≤ schwartzL2Norm (∂_{c} u) := schwartzL2Norm_nonneg _
  
  have hpow : |t| ^ (1 : ℝ) ≤ |t| ^ s :=
    Real.rpow_le_rpow_of_exponent_ge htpos h1 hs
  rw [Real.rpow_one] at hpow
  have hmul : 2 * |t| * schwartzL2Norm (∂_{c} u) ≤
      2 * schwartzL2Norm (∂_{c} u) * |t| ^ s := by
    have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * schwartzL2Norm (∂_{c} u))
    calc 2 * |t| * schwartzL2Norm (∂_{c} u)
        = 2 * schwartzL2Norm (∂_{c} u) * |t| := by ring
      _ ≤ 2 * schwartzL2Norm (∂_{c} u) * |t| ^ s := this
  linarith [hbase, hmul]

theorem holderNorm_le (c : V) (u : 𝓢(V, ℂ)) (s ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs : s ≤ 1) :
    holderNorm c s ε u ≤ 2 * schwartzL2Norm (∂_{c} u) := by
  unfold holderNorm
  apply csSup_le
  · 
    refine ⟨holderRatio c s (ε / 2) u, ⟨ε / 2, ?_, ?_, rfl⟩⟩
    · have : 0 < ε / 2 := by positivity
      exact abs_pos.mpr (ne_of_gt this)
    · rw [abs_of_pos (by positivity)]
      linarith
  · rintro r ⟨t, ht0, htlt, rfl⟩
    have ht : t ≠ 0 := abs_pos.mp ht0
    have h1 : |t| ≤ 1 := le_trans (le_of_lt htlt) hε1
    exact holderRatio_le c u s t ht hs h1

end Hormander

open scoped BigOperators

namespace Hormander

lemma two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

lemma add_le_sqrt_two_mul_sqrt_sq_add_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsq : (a + b) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h2, Real.sq_sqrt (by positivity)]
    nlinarith [two_mul_le_sq_add_sq a b]
  have hnonneg : 0 ≤ a + b := by linarith
  have hR : 0 ≤ Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2) := by positivity
  have habs := (sq_le_sq.mp hsq)
  rwa [abs_of_nonneg hnonneg, abs_of_nonneg hR] at habs

lemma sqrt_sq_add_sq_le_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg a, sq_nonneg b, ha, hb]

theorem estimate_31_to_32 (A B N C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hC : 0 ≤ C) (h31 : A ^ 2 ≤ C * (N ^ 2 + A * B)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ A ^ 2 ≤ C' * (N ^ 2 + B ^ 2) := by
  refine ⟨2 * C + C ^ 2, by positivity, ?_⟩
  have hAM : 2 * (C * A * B) ≤ A ^ 2 + (C * B) ^ 2 := by
    have h := two_mul_le_sq_add_sq A (C * B)
    nlinarith [h]
  have h1 : A ^ 2 ≤ C * N ^ 2 + (A ^ 2 + (C * B) ^ 2) / 2 := by
    nlinarith [h31, hAM]
  have h2 : A ^ 2 / 2 ≤ C * N ^ 2 + (C * B) ^ 2 / 2 := by
    nlinarith [h1]
  have h3 : A ^ 2 ≤ 2 * C * N ^ 2 + C ^ 2 * B ^ 2 := by
    nlinarith [h2]
  have h4 : 2 * C * N ^ 2 + C ^ 2 * B ^ 2 ≤ (2 * C + C ^ 2) * (N ^ 2 + B ^ 2) := by
    nlinarith [sq_nonneg N, sq_nonneg B, hC]
  linarith [h3, h4]

theorem estimate_33_34_to_35 (C3 C4 : ℝ) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (N T D S X0 : ℝ) (hN : 0 ≤ N) (hT : 0 ≤ T) (hD : 0 ≤ D) (hX0 : 0 ≤ X0)
    (h33 : T ^ 2 + X0 ^ 2 ≤ C3 * (N ^ 2 + D ^ 2))
    (h34 : S ≤ C4 * (T + X0)) :
    S ≤ C4 * Real.sqrt 2 * Real.sqrt C3 * (N + D) := by
  have h1 : T + X0 ≤ Real.sqrt 2 * Real.sqrt (T ^ 2 + X0 ^ 2) :=
    add_le_sqrt_two_mul_sqrt_sq_add_sq T X0 hT hX0
  have hsqrt2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h2 : Real.sqrt (T ^ 2 + X0 ^ 2) ≤ Real.sqrt (C3 * (N ^ 2 + D ^ 2)) :=
    Real.sqrt_le_sqrt h33
  have h3 : Real.sqrt (C3 * (N ^ 2 + D ^ 2)) = Real.sqrt C3 * Real.sqrt (N ^ 2 + D ^ 2) :=
    Real.sqrt_mul hC3 _
  have h4 : Real.sqrt (N ^ 2 + D ^ 2) ≤ N + D := sqrt_sq_add_sq_le_add N D hN hD
  have h5 : T + X0 ≤ Real.sqrt 2 * (Real.sqrt C3 * Real.sqrt (N ^ 2 + D ^ 2)) := by
    calc T + X0 ≤ Real.sqrt 2 * Real.sqrt (T ^ 2 + X0 ^ 2) := h1
      _ ≤ Real.sqrt 2 * Real.sqrt (C3 * (N ^ 2 + D ^ 2)) := by gcongr
      _ = Real.sqrt 2 * (Real.sqrt C3 * Real.sqrt (N ^ 2 + D ^ 2)) := by rw [h3]
  have h6 : S ≤ C4 * (Real.sqrt 2 * (Real.sqrt C3 * Real.sqrt (N ^ 2 + D ^ 2))) := by
    calc S ≤ C4 * (T + X0) := h34
      _ ≤ C4 * (Real.sqrt 2 * (Real.sqrt C3 * Real.sqrt (N ^ 2 + D ^ 2))) := by gcongr
  have h7 : C4 * (Real.sqrt 2 * (Real.sqrt C3 * Real.sqrt (N ^ 2 + D ^ 2))) ≤
      C4 * Real.sqrt 2 * Real.sqrt C3 * (N + D) := by
    have hcoef : (0 : ℝ) ≤ C4 * Real.sqrt 2 * Real.sqrt C3 := by positivity
    calc C4 * (Real.sqrt 2 * (Real.sqrt C3 * Real.sqrt (N ^ 2 + D ^ 2)))
        = (C4 * Real.sqrt 2 * Real.sqrt C3) * Real.sqrt (N ^ 2 + D ^ 2) := by ring
      _ ≤ (C4 * Real.sqrt 2 * Real.sqrt C3) * (N + D) :=
          mul_le_mul_of_nonneg_left h4 hcoef
  linarith [h6, h7]

theorem apriori_estimate_35 {E : Type*} (N T D S X0 : E → ℝ) (C3 C4 : ℝ)
    (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    (hN : ∀ v, 0 ≤ N v) (hT : ∀ v, 0 ≤ T v) (hD : ∀ v, 0 ≤ D v)
    (hX0 : ∀ v, 0 ≤ X0 v)
    (h33 : ∀ v, T v ^ 2 + X0 v ^ 2 ≤ C3 * (N v ^ 2 + D v ^ 2))
    (h34 : ∀ v, S v ≤ C4 * (T v + X0 v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, S v ≤ C * (N v + D v) := by
  refine ⟨C4 * Real.sqrt 2 * Real.sqrt C3, by positivity, ?_⟩
  intro v
  exact estimate_33_34_to_35 C3 C4 hC3 hC4 (N v) (T v) (D v) (S v) (X0 v)
    (hN v) (hT v) (hD v) (hX0 v) (h33 v) (h34 v)

theorem estimate_48_57_to_58 (C0 C1 K δ : ℝ) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hsmall : 2 * C0 * C1 * δ ≤ 1)
    (a b e t c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (het : e ≤ t)
    (h48 : a ≤ C0 * (b + e)) (h57 : b + e ≤ C1 * (t + c))
    (h416 : c ≤ δ * a + K * e) :
    a ≤ (2 * C0 * C1 + 2 * C0 * C1 * K) * t := by
  have h1 : a ≤ C0 * (C1 * (t + c)) := by
    have hcoef : (0 : ℝ) ≤ C0 := hC0
    have hmul := mul_le_mul_of_nonneg_left h57 hcoef
    linarith [h48, hmul]
  have h2 : a ≤ C0 * C1 * (t + (δ * a + K * e)) := by
    have hcoef : (0 : ℝ) ≤ C0 * C1 := by positivity
    have hc' : C0 * C1 * c ≤ C0 * C1 * (δ * a + K * e) :=
      mul_le_mul_of_nonneg_left h416 hcoef
    have hsum : C0 * C1 * (t + c) ≤ C0 * C1 * (t + (δ * a + K * e)) := by
      have := add_le_add (le_refl (C0 * C1 * t)) hc'
      nlinarith [this]
    linarith [h1, hsum]
  have h3 : C0 * C1 * δ * a ≤ a / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsmall ha
    nlinarith [hmul]
  have h4 : a ≤ C0 * C1 * (t + K * e) + a / 2 := by
    nlinarith [h2, h3]
  have h5 : a / 2 ≤ C0 * C1 * (t + K * e) := by linarith [h4]
  have h6 : C0 * C1 * (t + K * e) ≤ C0 * C1 * (t + K * t) := by
    have hcoef : (0 : ℝ) ≤ C0 * C1 := by positivity
    have hKe : K * e ≤ K * t := mul_le_mul_of_nonneg_left het hK
    have := add_le_add (le_refl t) hKe
    exact mul_le_mul_of_nonneg_left this hcoef
  have h7 : a ≤ 2 * (C0 * C1 * (t + K * t)) := by linarith [h5, h6]
  have h8 : 2 * (C0 * C1 * (t + K * t)) = (2 * C0 * C1 + 2 * C0 * C1 * K) * t := by ring
  linarith [h7, h8]

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace SchwartzMap

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem schwartzL2Norm_translate (a : V) (u : 𝓢(V, ℂ)) :
    schwartzL2Norm (translate a u) = schwartzL2Norm u := by
  unfold schwartzL2Norm schwartzL2NormSq
  rw [← SchwartzMap.integral_norm_sq_fourier (f := translate a u)]
  have h1 : (∫ ξ : V, ‖(𝓕 (translate a u)) ξ‖ ^ 2) = ∫ ξ : V, ‖(𝓕 u) ξ‖ ^ 2 := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with ξ
    rw [fourier_translate a u ξ, norm_mul, Circle.norm_coe, one_mul]
  rw [h1, SchwartzMap.integral_norm_sq_fourier (f := u)]

theorem schwartzL2Norm_add_le (f g : 𝓢(V, ℂ)) :
    schwartzL2Norm (f + g) ≤ Real.sqrt 2 * (schwartzL2Norm f + schwartzL2Norm g) := by
  unfold schwartzL2Norm schwartzL2NormSq
  have hsq : (∫ x : V, ‖(f + g) x‖ ^ 2)
      ≤ 2 * ((∫ x : V, ‖f x‖ ^ 2) + ∫ x : V, ‖g x‖ ^ 2) := by
    have h1 : (∫ x : V, ‖(f + g) x‖ ^ 2)
        ≤ ∫ x : V, (2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2) := by
      apply MeasureTheory.integral_mono (integrable_norm_sq_schwartz (f + g))
        (((integrable_norm_sq_schwartz f).const_mul 2).add
          ((integrable_norm_sq_schwartz g).const_mul 2))
      intro x
      have htri : ‖(f + g) x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
      have hnn1 : 0 ≤ ‖f x‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖g x‖ := norm_nonneg _
      have h0 : 0 ≤ ‖(f + g) x‖ := norm_nonneg _
      have h4 : ‖(f + g) x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
        pow_le_pow_left₀ h0 htri 2
      have h5 : (‖f x‖ + ‖g x‖) ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2 := by
        nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
      exact le_trans h4 h5
    have h2 : (∫ x : V, (2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2))
        = 2 * ((∫ x : V, ‖f x‖ ^ 2) + ∫ x : V, ‖g x‖ ^ 2) := by
      rw [MeasureTheory.integral_add ((integrable_norm_sq_schwartz f).const_mul 2)
        ((integrable_norm_sq_schwartz g).const_mul 2)]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      ring
    rw [h2] at h1
    exact h1
  have hsqrt := Real.sqrt_le_sqrt hsq
  
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hsqrt
  have hAB : Real.sqrt ((∫ x : V, ‖f x‖ ^ 2) + ∫ x : V, ‖g x‖ ^ 2)
      ≤ Real.sqrt (∫ x : V, ‖f x‖ ^ 2) + Real.sqrt (∫ x : V, ‖g x‖ ^ 2) := by
    rw [show (∫ x : V, ‖f x‖ ^ 2) + ∫ x : V, ‖g x‖ ^ 2
        = (Real.sqrt (∫ x : V, ‖f x‖ ^ 2)) ^ 2 + (Real.sqrt (∫ x : V, ‖g x‖ ^ 2)) ^ 2 by
      rw [Real.sq_sqrt (MeasureTheory.integral_nonneg fun x => sq_nonneg _),
        Real.sq_sqrt (MeasureTheory.integral_nonneg fun x => sq_nonneg _)]]
    exact sqrt_sq_add_sq_le_add _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc Real.sqrt (∫ x : V, ‖(f + g) x‖ ^ 2)
      ≤ Real.sqrt 2 * Real.sqrt ((∫ x : V, ‖f x‖ ^ 2) + ∫ x : V, ‖g x‖ ^ 2) := hsqrt
    _ ≤ Real.sqrt 2 * (Real.sqrt (∫ x : V, ‖f x‖ ^ 2) + Real.sqrt (∫ x : V, ‖g x‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hAB (Real.sqrt_nonneg 2)

theorem translate_add_sub_le (c d : V) (u : 𝓢(V, ℂ)) (t : ℝ) :
    schwartzL2Norm (translate (t • (c + d)) u - u) ≤
      Real.sqrt 2 * (schwartzL2Norm (translate (t • d) u - u) +
        schwartzL2Norm (translate (t • c) u - u)) := by
  have hgroup : translate (t • (c + d)) u = translate (t • c) (translate (t • d) u) := by
    rw [smul_add, translate_add]
  have hdecomp : translate (t • (c + d)) u - u =
      translate (t • c) (translate (t • d) u - u) + (translate (t • c) u - u) := by
    rw [hgroup, map_sub]
    abel
  rw [hdecomp]
  calc schwartzL2Norm (translate (t • c) (translate (t • d) u - u) +
        (translate (t • c) u - u))
      ≤ Real.sqrt 2 * (schwartzL2Norm (translate (t • c) (translate (t • d) u - u)) +
          schwartzL2Norm (translate (t • c) u - u)) := schwartzL2Norm_add_le _ _
    _ = Real.sqrt 2 * (schwartzL2Norm (translate (t • d) u - u) +
          schwartzL2Norm (translate (t • c) u - u)) := by
        rw [schwartzL2Norm_translate (t • c) (translate (t • d) u - u)]

theorem holderRatio_add_le (c d : V) (u : 𝓢(V, ℂ)) (s t : ℝ) (ht : t ≠ 0) :
    holderRatio (c + d) s t u ≤
      Real.sqrt 2 * (holderRatio c s t u + holderRatio d s t u) := by
  unfold holderRatio
  have hpos : 0 < |t| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr ht) s
  have h := translate_add_sub_le c d u t
  calc schwartzL2Norm (translate (t • (c + d)) u - u) / |t| ^ s
      ≤ (Real.sqrt 2 * (schwartzL2Norm (translate (t • d) u - u) +
          schwartzL2Norm (translate (t • c) u - u))) / |t| ^ s :=
        div_le_div_of_nonneg_right h (le_of_lt hpos)
    _ = Real.sqrt 2 * (schwartzL2Norm (translate (t • c) u - u) / |t| ^ s +
          schwartzL2Norm (translate (t • d) u - u) / |t| ^ s) := by ring

theorem holderRatio_sum_le (c : V) (u w : 𝓢(V, ℂ)) (s t : ℝ) (ht : t ≠ 0) :
    holderRatio c s t (u + w) ≤
      Real.sqrt 2 * (holderRatio c s t u + holderRatio c s t w) := by
  unfold holderRatio
  have hpos : 0 < |t| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr ht) s
  have hdec : translate (t • c) (u + w) - (u + w) =
      (translate (t • c) u - u) + (translate (t • c) w - w) := by
    rw [map_add]
    abel
  rw [hdec]
  calc schwartzL2Norm ((translate (t • c) u - u) + (translate (t • c) w - w)) / |t| ^ s
      ≤ (Real.sqrt 2 * (schwartzL2Norm (translate (t • c) u - u) +
          schwartzL2Norm (translate (t • c) w - w))) / |t| ^ s :=
        div_le_div_of_nonneg_right (schwartzL2Norm_add_le _ _) (le_of_lt hpos)
    _ = Real.sqrt 2 * (schwartzL2Norm (translate (t • c) u - u) / |t| ^ s +
          schwartzL2Norm (translate (t • c) w - w) / |t| ^ s) := by ring

lemma holderRatio_set_bddAbove (c : V) (s ε : ℝ) (u : 𝓢(V, ℂ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs : s ≤ 1) :
    BddAbove { r : ℝ | ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧ r = holderRatio c s t u } := by
  refine ⟨2 * schwartzL2Norm (∂_{c} u), ?_⟩
  rintro r ⟨t, ht0, htlt, rfl⟩
  exact holderRatio_le c u s t (abs_pos.mp ht0) hs (le_trans (le_of_lt htlt) hε1)

theorem holderNorm_nonneg (c : V) (s ε : ℝ) (u : 𝓢(V, ℂ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs : s ≤ 1) :
    0 ≤ holderNorm c s ε u := by
  unfold holderNorm
  have hne : { r : ℝ | ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧ r = holderRatio c s t u }.Nonempty := by
    refine ⟨holderRatio c s (ε / 2) u, ⟨ε / 2, ?_, ?_, rfl⟩⟩
    · exact abs_pos.mpr (ne_of_gt (by positivity : (0:ℝ) < ε / 2))
    · rw [abs_of_pos (by positivity : (0:ℝ) < ε / 2)]; linarith
  obtain ⟨x, hx⟩ := hne
  have hx0 : 0 ≤ x := by
    obtain ⟨t, ht0, htlt, rfl⟩ := hx
    unfold holderRatio
    exact div_nonneg (schwartzL2Norm_nonneg _)
      (le_of_lt (Real.rpow_pos_of_pos ht0 s))
  have hb := holderRatio_set_bddAbove c s ε u hε0 hε1 hs
  have hxle : x ≤ sSup { r : ℝ | ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧ r = holderRatio c s t u } :=
    le_csSup hb hx
  linarith

theorem holderNorm_mono_ε (c : V) (s : ℝ) (u : 𝓢(V, ℂ)) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₁₁ : ε₁ ≤ 1) (hε₁ε₂ : ε₁ ≤ ε₂) (hε₂₁ : ε₂ ≤ 1) (hs : s ≤ 1) :
    holderNorm c s ε₁ u ≤ holderNorm c s ε₂ u := by
  unfold holderNorm
  apply csSup_le
  · refine ⟨holderRatio c s (ε₁ / 2) u, ε₁ / 2, ?_, ?_, rfl⟩
    · exact abs_pos.mpr (ne_of_gt (by positivity : (0:ℝ) < ε₁ / 2))
    · rw [abs_of_pos (by positivity : (0:ℝ) < ε₁ / 2)]; linarith
  · rintro r ⟨t, ht0, htlt, rfl⟩
    exact le_csSup (holderRatio_set_bddAbove c s ε₂ u (by linarith) hε₂₁ hs)
      (Set.mem_setOf.mpr ⟨t, ht0, by linarith, rfl⟩)

theorem holderNorm_add_le (c : V) (s ε : ℝ) (u w : 𝓢(V, ℂ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs : s ≤ 1) :
    holderNorm c s ε (u + w) ≤ Real.sqrt 2 * (holderNorm c s ε u + holderNorm c s ε w) := by
  unfold holderNorm
  apply csSup_le
  · refine ⟨holderRatio c s (ε / 2) (u + w), ⟨ε / 2, ?_, ?_, rfl⟩⟩
    · exact abs_pos.mpr (ne_of_gt (by positivity : (0:ℝ) < ε / 2))
    · rw [abs_of_pos (by positivity : (0:ℝ) < ε / 2)]; linarith
  · rintro r ⟨t, ht0, htlt, rfl⟩
    have ht : t ≠ 0 := abs_pos.mp ht0
    have h1 : |t| ≤ 1 := le_trans (le_of_lt htlt) hε1
    have hb_u := holderRatio_set_bddAbove c s ε u hε0 hε1 hs
    have hb_w := holderRatio_set_bddAbove c s ε w hε0 hε1 hs
    have hle_u : holderRatio c s t u ≤ holderNorm c s ε u :=
      le_csSup hb_u ⟨t, ht0, htlt, rfl⟩
    have hle_w : holderRatio c s t w ≤ holderNorm c s ε w :=
      le_csSup hb_w ⟨t, ht0, htlt, rfl⟩
    calc holderRatio c s t (u + w)
        ≤ Real.sqrt 2 * (holderRatio c s t u + holderRatio c s t w) := holderRatio_sum_le c u w s t ht
      _ ≤ Real.sqrt 2 * (holderNorm c s ε u + holderNorm c s ε w) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
          linarith [hle_u, hle_w]

end Hormander

open scoped BigOperators

namespace Hormander

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def opProd (S : ℕ → E →L[ℝ] E) : ℕ → E →L[ℝ] E
  | 0 => 1
  | k + 1 => opProd S k * S k

@[simp] lemma opProd_zero (S : ℕ → E →L[ℝ] E) : opProd S 0 = 1 := rfl

lemma opProd_succ (S : ℕ → E →L[ℝ] E) (k : ℕ) :
    opProd S (k + 1) = opProd S k * S k := rfl

lemma norm_opProd_le (S : ℕ → E →L[ℝ] E) (hS : ∀ i, ‖S i‖ ≤ 1) :
    ∀ k, ‖opProd S k‖ ≤ 1
  | 0 => by
      show ‖(1 : E →L[ℝ] E)‖ ≤ 1
      rw [show (1 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E from rfl]
      exact ContinuousLinearMap.norm_id_le
  | k + 1 => by
      rw [opProd_succ]
      calc ‖opProd S k * S k‖ ≤ ‖opProd S k‖ * ‖S k‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := by
            gcongr
            · exact norm_opProd_le S hS k
            · exact hS k
        _ = 1 := by norm_num

theorem norm_opProd_apply_sub_le (S : ℕ → E →L[ℝ] E) (hS : ∀ i, ‖S i‖ ≤ 1) :
    ∀ (k : ℕ) (u : E),
      ‖opProd S k u - u‖ ≤ ∑ i ∈ Finset.range k, ‖S i u - u‖
  | 0, u => by simp
  | k + 1, u => by
      
      have hsplit : opProd S (k + 1) u - u =
          opProd S k (S k u) - opProd S k u + (opProd S k u - u) := by
        rw [opProd_succ, ContinuousLinearMap.mul_apply]
        abel
      rw [hsplit]
      calc ‖opProd S k (S k u) - opProd S k u + (opProd S k u - u)‖
          ≤ ‖opProd S k (S k u) - opProd S k u‖ + ‖opProd S k u - u‖ :=
            norm_add_le _ _
        _ = ‖opProd S k (S k u - u)‖ + ‖opProd S k u - u‖ := by
            rw [map_sub]
        _ ≤ ‖opProd S k‖ * ‖S k u - u‖ + ∑ i ∈ Finset.range k, ‖S i u - u‖ :=
            add_le_add ((opProd S k).le_opNorm _)
              (norm_opProd_apply_sub_le S hS k u)
        _ ≤ 1 * ‖S k u - u‖ + ∑ i ∈ Finset.range k, ‖S i u - u‖ := by
            have h1 : ‖opProd S k‖ * ‖S k u - u‖ ≤ 1 * ‖S k u - u‖ :=
              mul_le_mul_of_nonneg_right (norm_opProd_le S hS k) (norm_nonneg _)
            linarith
        _ = ∑ i ∈ Finset.range k, ‖S i u - u‖ + ‖S k u - u‖ := by ring
        _ = ∑ i ∈ Finset.range (k + 1), ‖S i u - u‖ := by
            rw [Finset.sum_range_succ]

theorem opProd_comp_sub_le (S : ℕ → E →L[ℝ] E) (hS : ∀ i, ‖S i‖ ≤ 1)
    (k : ℕ) (H : E → E) (T : E →L[ℝ] E)
    (hdecomp : ∀ u, T u = opProd S k (H u)) (u : E) :
    ‖T u - u‖ ≤ ∑ i ∈ Finset.range k, ‖S i u - u‖ + ‖H u - u‖ := by
  have hsplit : T u - u = opProd S k (H u - u) + (opProd S k u - u) := by
    rw [hdecomp, map_sub]
    abel
  calc ‖T u - u‖ ≤ ‖opProd S k (H u - u)‖ + ‖opProd S k u - u‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ ‖opProd S k‖ * ‖H u - u‖ + ∑ i ∈ Finset.range k, ‖S i u - u‖ :=
        add_le_add ((opProd S k).le_opNorm _)
          (norm_opProd_apply_sub_le S hS k u)
    _ ≤ 1 * ‖H u - u‖ + ∑ i ∈ Finset.range k, ‖S i u - u‖ := by
        have h1 : ‖opProd S k‖ * ‖H u - u‖ ≤ 1 * ‖H u - u‖ :=
          mul_le_mul_of_nonneg_right (norm_opProd_le S hS k) (norm_nonneg _)
        linarith
    _ = ∑ i ∈ Finset.range k, ‖S i u - u‖ + ‖H u - u‖ := by ring

theorem lemma45_abstract (S : ℕ → E →L[ℝ] E) (hS : ∀ i, ‖S i‖ ≤ 1)
    (k : ℕ) (H : E → E) (T : E →L[ℝ] E)
    (hdecomp : ∀ u, T u = opProd S k (H u))
    (C : ℝ) (N : ℕ) (t : ℝ) (hH : ∀ u, ‖H u - u‖ ≤ C * t ^ N * ‖u‖) :
    ∀ u, ‖T u - u‖ ≤ ∑ i ∈ Finset.range k, ‖S i u - u‖ + C * t ^ N * ‖u‖ := by
  intro u
  have h := opProd_comp_sub_le S hS k H T hdecomp u
  have h2 := hH u
  linarith

theorem lemma46_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℕ → E →L[ℝ] E) (hS : ∀ i, ‖S i‖ ≤ 1) (k : ℕ)
    (H : E → E) (T : E →L[ℝ] E) (hdecomp : ∀ u, T u = opProd S k (H u))
    (C1 C2 C3 t α A : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (ht : 0 ≤ t) (hA : 0 ≤ A) (u : E)
    (hIH : ∀ i, ‖S i u - u‖ ≤ C1 * t ^ α * A + C2 * t * ‖u‖)
    (hH : ‖H u - u‖ ≤ C3 * t * ‖u‖) :
    ‖T u - u‖ ≤ (k : ℝ) * (C1 * t ^ α * A) + ((k : ℝ) * C2 + C3) * t * ‖u‖ := by
  have hbase := opProd_comp_sub_le S hS k H T hdecomp u
  have hsum : ∑ i ∈ Finset.range k, ‖S i u - u‖
      ≤ ∑ _i ∈ Finset.range k, (C1 * t ^ α * A + C2 * t * ‖u‖) :=
    Finset.sum_le_sum fun i _ => hIH i
  have hsum' : ∑ _i ∈ Finset.range k, (C1 * t ^ α * A + C2 * t * ‖u‖)
      = (k : ℝ) * (C1 * t ^ α * A + C2 * t * ‖u‖) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  nlinarith [hbase, hsum, hH, hsum', hk, hu, hC1, hC2, hC3, ht, hA, sq_nonneg t]

theorem lemma46_abstract_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℕ → E →L[ℝ] E) (hS : ∀ i, ‖S i‖ ≤ 1) (k : ℕ)
    (H : E → E) (T : E →L[ℝ] E) (hdecomp : ∀ u, T u = opProd S k (H u))
    (C1 C2 C3 t α A : ℝ) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hA : 0 ≤ A) (u : E)
    (N : ℕ) (hN : 1 ≤ N)
    (hIH : ∀ i, ‖S i u - u‖ ≤ C1 * t ^ α * A + C2 * t * ‖u‖)
    (hH : ‖H u - u‖ ≤ C3 * t ^ N * ‖u‖) :
    ‖T u - u‖ ≤ (k : ℝ) * (C1 * t ^ α * A) + ((k : ℝ) * C2 + C3) * t * ‖u‖ := by
  have hpow : t ^ N ≤ t := pow_le_of_le_one ht ht1 (by omega)
  have hH' : ‖H u - u‖ ≤ C3 * t * ‖u‖ := by
    have h1 : C3 * t ^ N * ‖u‖ ≤ C3 * t * ‖u‖ := by
      have h2 : C3 * t ^ N ≤ C3 * t := mul_le_mul_of_nonneg_left hpow hC3
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg u)
    linarith [hH, h1]
  exact lemma46_abstract S hS k H T hdecomp C1 C2 C3 t α A hC1 hC2 hC3 ht hA u hIH hH'

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma pairing_sum_right {n : ℕ} (f : 𝓢(V, ℂ)) (H : Fin n → 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (f x) ((∑ i : Fin n, H i) x)) =
      ∑ i : Fin n, ∫ x, inner ℂ (f x) (H i x) := by
  rw [show (fun x => inner ℂ (f x) ((∑ i : Fin n, H i) x)) =
      fun x => ∑ i : Fin n, inner ℂ (f x) (H i x) by
    funext x
    rw [sum_apply, inner_sum]]
  rw [integral_finset_sum]
  intro i _
  exact integrable_inner_schwartz f (H i)

lemma pairing_sum_left {n : ℕ} (H : Fin n → 𝓢(V, ℂ)) (g : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ ((∑ i : Fin n, H i) x) (g x)) =
      ∑ i : Fin n, ∫ x, inner ℂ (H i x) (g x) := by
  rw [show (fun x => inner ℂ ((∑ i : Fin n, H i) x) (g x)) =
      fun x => ∑ i : Fin n, inner ℂ (H i x) (g x) by
    funext x
    rw [sum_apply, sum_inner]]
  rw [integral_finset_sum]
  intro i _
  exact integrable_inner_schwartz (H i) g

lemma pairing_smul_right (f g : 𝓢(V, ℂ)) (c : ℂ) :
    (∫ x, inner ℂ (f x) ((c • g) x)) = c * ∫ x, inner ℂ (f x) (g x) := by
  rw [show (fun x => inner ℂ (f x) ((c • g) x)) = fun x => c * inner ℂ (f x) (g x) by
    funext x
    rw [smul_apply, inner_smul_right]]
  rw [integral_const_mul]

lemma pairing_smul_left (f g : 𝓢(V, ℂ)) (c : ℂ) :
    (∫ x, inner ℂ ((c • f) x) (g x)) =
      (starRingEnd ℂ) c * ∫ x, inner ℂ (f x) (g x) := by
  rw [show (fun x => inner ℂ ((c • f) x) (g x)) =
      fun x => (starRingEnd ℂ) c * inner ℂ (f x) (g x) by
    funext x
    rw [smul_apply, inner_smul_left]]
  rw [integral_const_mul]

section Const

variable {r : ℕ}

noncomputable def constField (c : Fin r → ℝ) (v : Fin r → V) (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  ∑ i : Fin r, (c i : ℂ) • (∂_{v i} f)

theorem constField_adjoint (c : Fin r → ℝ) (v : Fin r → V) (f g : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (f x) (constField c v g x)) =
      -(∫ x, inner ℂ (constField c v f x) (g x)) := by
  rw [show (∫ x, inner ℂ (f x) (constField c v g x)) =
      ∑ i : Fin r, (c i : ℂ) * ∫ x, inner ℂ (f x) ((∂_{v i} g) x) by
    rw [constField]
    rw [pairing_sum_right]
    exact Finset.sum_congr rfl fun i _ => pairing_smul_right f (∂_{v i} g) (c i)]
  rw [show (∫ x, inner ℂ (constField c v f x) (g x)) =
      ∑ i : Fin r, (c i : ℂ) * ∫ x, inner ℂ ((∂_{v i} f) x) (g x) by
    rw [constField]
    rw [pairing_sum_left]
    exact Finset.sum_congr rfl fun i _ => by
      rw [pairing_smul_left, Complex.conj_ofReal]]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [lineDerivOp_skew_adjoint]
  ring

theorem constField_second_re (c : Fin r → ℝ) (v : Fin r → V) (f : 𝓢(V, ℂ)) :
    (∫ x, (inner ℂ (f x) (constField c v (constField c v f) x)).re) =
      -(∫ x, ‖constField c v f x‖ ^ 2) := by
  have h := constField_adjoint c v f (constField c v f)
  have hI1 : Integrable (fun x => inner ℂ (f x) (constField c v (constField c v f) x)) :=
    integrable_inner_schwartz f (constField c v (constField c v f))
  have hI2 : Integrable (fun x => inner ℂ (constField c v f x) (constField c v f x)) :=
    integrable_inner_schwartz (constField c v f) (constField c v f)
  have hre : (∫ x, inner ℂ (f x) (constField c v (constField c v f) x)).re =
      -((∫ x, inner ℂ (constField c v f x) (constField c v f x)).re) := by
    have := congrArg Complex.re h
    rwa [Complex.neg_re] at this
  have e1 : (∫ x, inner ℂ (f x) (constField c v (constField c v f) x)).re =
      ∫ x, (inner ℂ (f x) (constField c v (constField c v f) x)).re :=
    (integral_re_of_integrable hI1).symm
  have e2 : (∫ x, inner ℂ (constField c v f x) (constField c v f x)).re =
      ∫ x, ‖constField c v f x‖ ^ 2 := by
    rw [← integral_re_of_integrable hI2]
    apply integral_congr_ae
    filter_upwards with x
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (constField c v f x)).symm
  rw [← e1, ← e2]
  exact hre

theorem constField_first_re (c : Fin r → ℝ) (v : Fin r → V) (f : 𝓢(V, ℂ)) :
    (∫ x, (inner ℂ (f x) (constField c v f x)).re) = 0 := by
  have h := constField_adjoint c v f f
  have hI1 : Integrable (fun x => inner ℂ (f x) (constField c v f x)) :=
    integrable_inner_schwartz f (constField c v f)
  have hI2 : Integrable (fun x => inner ℂ (constField c v f x) (f x)) :=
    integrable_inner_schwartz (constField c v f) f
  have hre : (∫ x, inner ℂ (f x) (constField c v f x)).re =
      -((∫ x, inner ℂ (constField c v f x) (f x)).re) := by
    have := congrArg Complex.re h
    rwa [Complex.neg_re] at this
  have e1 : (∫ x, (inner ℂ (f x) (constField c v f x)).re) =
      (∫ x, inner ℂ (f x) (constField c v f x)).re :=
    integral_re_of_integrable hI1
  have e2 : (∫ x, (inner ℂ (constField c v f x) (f x)).re) =
      (∫ x, inner ℂ (constField c v f x) (f x)).re :=
    integral_re_of_integrable hI2
  have hre' : (∫ x, (inner ℂ (f x) (constField c v f x)).re) =
      -((∫ x, (inner ℂ (constField c v f x) (f x)).re)) := by
    rw [e1, e2]
    exact hre
  have hsym : (∫ x, (inner ℂ (constField c v f x) (f x)).re) =
      ∫ x, (inner ℂ (f x) (constField c v f x)).re := by
    apply integral_congr_ae
    filter_upwards with x
    exact (inner_re_symm (𝕜 := ℂ) (E := ℂ) (f x) ((constField c v f) x)).symm
  linarith [hre', hsym]

lemma pairing_real_smul_right (f g : 𝓢(V, ℂ)) (c : ℝ) :
    (∫ x, inner ℂ (f x) ((c • g) x)) = (c : ℂ) * ∫ x, inner ℂ (f x) (g x) := by
  rw [show (fun x => inner ℂ (f x) ((c • g) x)) =
      fun x => (c : ℂ) * inner ℂ (f x) (g x) by
    funext x
    rw [smul_apply, Complex.real_smul, inner_mul_right]]
  rw [integral_const_mul]

lemma pairing_add_right (f g h : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (f x) ((g + h) x)) =
      (∫ x, inner ℂ (f x) (g x)) + ∫ x, inner ℂ (f x) (h x) := by
  rw [show (fun x => inner ℂ (f x) ((g + h) x)) =
      fun x => inner ℂ (f x) (g x) + inner ℂ (f x) (h x) by
    funext x
    rw [show (g + h) x = g x + h x from rfl, inner_add_right]]
  rw [integral_add (integrable_inner_schwartz f g) (integrable_inner_schwartz f h)]
lemma integral_re_inner_self (f : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (f x) (f x)).re = ∫ x, ‖f x‖ ^ 2 := by
  rw [← integral_re_of_integrable (integrable_inner_schwartz f f)]
  apply integral_congr_ae
  filter_upwards with x
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm
variable {m : ℕ}
noncomputable def constP (C2 : Fin m → Fin r → ℝ) (w2 : Fin m → Fin r → V)
    (c0 : Fin r → ℝ) (w0 : Fin r → V) (c : ℝ) (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  (∑ j : Fin m, constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f)) +
    constField c0 w0 f + c • f
lemma constP_integral_re (C2 : Fin m → Fin r → ℝ) (w2 : Fin m → Fin r → V)
    (c0 : Fin r → ℝ) (w0 : Fin r → V) (c : ℝ) (f : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (f x) (constP C2 w2 c0 w0 c f x)).re =
      -(∑ j : Fin m, ∫ x, ‖constField (C2 j) (w2 j) f x‖ ^ 2)
        + c * ∫ x, ‖f x‖ ^ 2 := by
  
  have hA : (∫ x, inner ℂ (f x) (constP C2 w2 c0 w0 c f x)) =
      (∑ j : Fin m, ∫ x, inner ℂ (f x)
        (constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f) x)) +
      (∫ x, inner ℂ (f x) (constField c0 w0 f x)) +
      (c : ℂ) * ∫ x, inner ℂ (f x) (f x) := by
    rw [constP]
    rw [show (fun x => inner ℂ (f x)
        (((∑ j : Fin m, constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f)) +
          constField c0 w0 f + c • f) x)) =
        fun x => inner ℂ (f x)
          (((∑ j : Fin m, constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f)) +
            constField c0 w0 f) x) + inner ℂ (f x) ((c • f) x) by
      funext x
      rw [show (((∑ j : Fin m, constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f)) +
          constField c0 w0 f + c • f) x) =
          (((∑ j : Fin m, constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f)) +
            constField c0 w0 f) x) + ((c • f) x) from rfl]
      rw [inner_add_right]]
    rw [integral_add (integrable_inner_schwartz f _) (integrable_inner_schwartz f _)]
    rw [show (fun x => inner ℂ (f x)
        (((∑ j : Fin m, constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f)) +
          constField c0 w0 f) x)) =
        fun x => inner ℂ (f x)
          ((∑ j : Fin m, constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f)) x) +
          inner ℂ (f x) (constField c0 w0 f x) by
      funext x
      rw [show (((∑ j : Fin m, constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f)) +
          constField c0 w0 f) x) =
          ((∑ j : Fin m, constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f)) x) +
          constField c0 w0 f x from rfl]
      rw [inner_add_right]]
    rw [integral_add (integrable_inner_schwartz f _) (integrable_inner_schwartz f _)]
    rw [pairing_sum_right, pairing_real_smul_right]
  
  have hre : (∫ x, inner ℂ (f x) (constP C2 w2 c0 w0 c f x)).re =
      (∑ j : Fin m, (∫ x, inner ℂ (f x)
        (constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f) x)).re)
        + (∫ x, inner ℂ (f x) (constField c0 w0 f x)).re
        + c * (∫ x, inner ℂ (f x) (f x)).re := by
    rw [hA]
    rw [Complex.add_re, Complex.add_re]
    rw [show ((c : ℂ) * ∫ x, inner ℂ (f x) (f x)).re =
        c * (∫ x, inner ℂ (f x) (f x)).re from by
      rw [Complex.mul_re]
      simp]
    rw [Complex.re_sum]
  
  have h2 : ∀ j : Fin m, (∫ x, inner ℂ (f x)
        (constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f) x)).re =
      ∫ x, (inner ℂ (f x)
        (constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f) x)).re :=
    fun j => (integral_re_of_integrable (integrable_inner_schwartz f _)).symm
  have h3 : (∫ x, inner ℂ (f x) (constField c0 w0 f x)).re =
      ∫ x, (inner ℂ (f x) (constField c0 w0 f x)).re :=
    (integral_re_of_integrable (integrable_inner_schwartz f _)).symm
  rw [hre]
  simp only [h2, h3, integral_re_inner_self]
  rw [show (∑ j : Fin m, ∫ x, (inner ℂ (f x)
        (constField (C2 j) (w2 j) (constField (C2 j) (w2 j) f) x)).re) =
      ∑ j : Fin m, -(∫ x, ‖constField (C2 j) (w2 j) f x‖ ^ 2) from by
    apply Finset.sum_congr rfl
    intro j _
    rw [constField_second_re]]
  rw [show (∫ x, (inner ℂ (f x) (constField c0 w0 f x)).re) = 0 from
    constField_first_re c0 w0 f]
  rw [Finset.sum_neg_distrib]
  ring

theorem apriori_3_1_const (C2 : Fin m → Fin r → ℝ) (w2 : Fin m → Fin r → V)
    (c0 : Fin r → ℝ) (w0 : Fin r → V) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : 𝓢(V, ℂ),
      (∑ j : Fin m, ∫ x, ‖constField (C2 j) (w2 j) f x‖ ^ 2)
        + (∫ x, ‖f x‖ ^ 2)
        ≤ K * (∫ x, ‖f x‖ ^ 2)
          - (∫ x, inner ℂ (f x) (constP C2 w2 c0 w0 c f x)).re := by
  refine ⟨|c| + 2, by positivity, fun f => ?_⟩
  have h := constP_integral_re C2 w2 c0 w0 c f
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hK : (1 : ℝ) ≤ |c| + 2 - c := by
    have h1 := le_abs_self c
    linarith
  have hstep : (∫ x, ‖f x‖ ^ 2) ≤ (|c| + 2 - c) * (∫ x, ‖f x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hK hI
    simpa using this
  have hfac : (|c| + 2 - c) * (∫ x, ‖f x‖ ^ 2) =
      (|c| + 2) * (∫ x, ‖f x‖ ^ 2) - c * (∫ x, ‖f x‖ ^ 2) := by ring
  linarith [h, hstep, hfac, hI]

end Const

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {r m : ℕ}

noncomputable def varP (C2 : Fin m → Fin r → 𝓢(V, ℝ)) (w2 : Fin m → Fin r → V)
    (a0 : Fin r → 𝓢(V, ℝ)) (w0 : Fin r → V) (c : ℝ) (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  (∑ j : Fin m, sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f)) +
    sumField a0 w0 f + c • f

lemma varP_integral_re (C2 : Fin m → Fin r → 𝓢(V, ℝ)) (w2 : Fin m → Fin r → V)
    (a0 : Fin r → 𝓢(V, ℝ)) (w0 : Fin r → V) (c : ℝ) (f : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (f x) (varP C2 w2 a0 w0 c f x)).re =
      (∑ j : Fin m, (∫ x, inner ℂ (f x)
        (sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f) x)).re)
        + (∫ x, inner ℂ (f x) (sumField a0 w0 f x)).re
        + c * (∫ x, inner ℂ (f x) (f x)).re := by
  have hA : (∫ x, inner ℂ (f x) (varP C2 w2 a0 w0 c f x)) =
      (∑ j : Fin m, ∫ x, inner ℂ (f x)
        (sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f) x)) +
      (∫ x, inner ℂ (f x) (sumField a0 w0 f x)) +
      (c : ℂ) * ∫ x, inner ℂ (f x) (f x) := by
    rw [varP]
    
    rw [show (fun x => inner ℂ (f x)
        (((∑ j : Fin m, sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f)) +
          sumField a0 w0 f + c • f) x)) =
        fun x => inner ℂ (f x)
          (((∑ j : Fin m, sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f)) +
            sumField a0 w0 f) x) + inner ℂ (f x) ((c • f) x) by
      funext x
      rw [show (((∑ j : Fin m, sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f)) +
          sumField a0 w0 f + c • f) x) =
          (((∑ j : Fin m, sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f)) +
            sumField a0 w0 f) x) + ((c • f) x) from rfl]
      rw [inner_add_right]]
    rw [integral_add (integrable_inner_schwartz f _) (integrable_inner_schwartz f _)]
    rw [show (fun x => inner ℂ (f x)
        (((∑ j : Fin m, sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f)) +
          sumField a0 w0 f) x)) =
        fun x => inner ℂ (f x)
          ((∑ j : Fin m, sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f)) x) +
          inner ℂ (f x) (sumField a0 w0 f x) by
      funext x
      rw [show (((∑ j : Fin m, sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f)) +
          sumField a0 w0 f) x) =
          ((∑ j : Fin m, sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f)) x) +
          sumField a0 w0 f x from rfl]
      rw [inner_add_right]]
    rw [integral_add (integrable_inner_schwartz f _) (integrable_inner_schwartz f _)]
    rw [pairing_sum_right, pairing_real_smul_right]
  rw [hA]
  rw [Complex.add_re, Complex.add_re, Complex.re_sum]
  rw [show ((c : ℂ) * ∫ x, inner ℂ (f x) (f x)).re =
      c * (∫ x, inner ℂ (f x) (f x)).re from by
    rw [Complex.mul_re]
    simp]

theorem apriori_3_1_var (C2 : Fin m → Fin r → 𝓢(V, ℝ)) (w2 : Fin m → Fin r → V)
    (a0 : Fin r → 𝓢(V, ℝ)) (w0 : Fin r → V) (c : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : 𝓢(V, ℂ),
      (∑ j : Fin m, ∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2)
        + (∫ x, ‖f x‖ ^ 2)
        ≤ K * (∫ x, ‖f x‖ ^ 2)
          - (∫ x, inner ℂ (f x) (varP C2 w2 a0 w0 c f x)).re := by
  choose M hM using fun j : Fin m => bounded_dIntegrand (C2 j) (w2 j)
  obtain ⟨M0, hM0⟩ := schwartz_bounded_real (divCoeff a0 w0)
  have hKnonneg : (0 : ℝ) ≤ (1 / 2) * (∑ j : Fin m, |M j|) + (1 / 2) * |M0| + |c| + 1 := by
    positivity
  refine ⟨(1 / 2) * (∑ j : Fin m, |M j|) + (1 / 2) * |M0| + |c| + 1, hKnonneg, fun f => ?_⟩
  have hI : (0 : ℝ) ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  
  have hJlow : ∀ j : Fin m,
      (∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2)
        - (1 / 2) * |M j| * (∫ x, ‖f x‖ ^ 2)
        ≤ -((∫ x, inner ℂ (f x)
          (sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f) x)).re) := by
    intro j
    have hJ := neg_re_secondOrder (C2 j) (w2 j) f
    have hD := integral_dIntegrand_le (C2 j) (w2 j) f (M := |M j|) (fun x =>
      le_trans (hM j x) (le_abs_self _))
    linarith [hJ, hD]
  have hsum : (∑ j : Fin m, ((∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2)
        - (1 / 2) * |M j| * (∫ x, ‖f x‖ ^ 2)))
      ≤ ∑ j : Fin m, -((∫ x, inner ℂ (f x)
        (sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f) x)).re) :=
    Finset.sum_le_sum fun j _ => hJlow j
  have hsum2 : (∑ j : Fin m, ((∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2)
        - (1 / 2) * |M j| * (∫ x, ‖f x‖ ^ 2)))
      = (∑ j : Fin m, ∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2)
        - (1 / 2) * (∑ j : Fin m, |M j|) * (∫ x, ‖f x‖ ^ 2) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hA : (∑ j : Fin m, -((∫ x, inner ℂ (f x)
        (sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f) x)).re))
      ≥ (∑ j : Fin m, ∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2)
        - (1 / 2) * (∑ j : Fin m, |M j|) * (∫ x, ‖f x‖ ^ 2) := by
    linarith [hsum, hsum2]
  
  have hJ0 : (∫ x, inner ℂ (f x) (sumField a0 w0 f x)).re
      = -(1 / 2) * (∫ x, (divCoeff a0 w0 x) * ‖f x‖ ^ 2) := by
    have h := sumField_firstOrder_two_re a0 w0 f
    have hre : (∫ x, inner ℂ (f x) (sumField a0 w0 f x)).re
        = ∫ x, (inner ℂ (f x) (sumField a0 w0 f x)).re :=
      (integral_re_of_integrable (integrable_inner_schwartz f (sumField a0 w0 f))).symm
    linarith [h]
  have hD0 : -(M0 * (∫ x, ‖f x‖ ^ 2)) ≤ ∫ x, (divCoeff a0 w0 x) * ‖f x‖ ^ 2 := by
    refine integral_lower_bound (divCoeff a0 w0) f ?_
    intro x
    have h1 : |divCoeff a0 w0 x| ≤ M0 := by
      have := hM0 x
      rwa [Real.norm_eq_abs] at this
    have h2 : -M0 ≤ -|divCoeff a0 w0 x| := by linarith
    have h3 : -|divCoeff a0 w0 x| ≤ divCoeff a0 w0 x := neg_abs_le _
    linarith
  have hJ0low : -(1 / 2) * |M0| * (∫ x, ‖f x‖ ^ 2)
      ≤ -((∫ x, inner ℂ (f x) (sumField a0 w0 f x)).re) := by
    have hpos : (0 : ℝ) ≤ (1 / 2) * (∫ x, ‖f x‖ ^ 2) := by positivity
    have hmul : (1 / 2) * M0 * (∫ x, ‖f x‖ ^ 2) ≤ (1 / 2) * |M0| * (∫ x, ‖f x‖ ^ 2) := by
      calc (1 / 2) * M0 * (∫ x, ‖f x‖ ^ 2) = M0 * ((1 / 2) * (∫ x, ‖f x‖ ^ 2)) := by ring
        _ ≤ |M0| * ((1 / 2) * (∫ x, ‖f x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right (le_abs_self M0) hpos
        _ = (1 / 2) * |M0| * (∫ x, ‖f x‖ ^ 2) := by ring
    linarith [hJ0, hD0, hmul]
  
  have hexp := varP_integral_re C2 w2 a0 w0 c f
  have hIf : (∫ x, inner ℂ (f x) (f x)).re = ∫ x, ‖f x‖ ^ 2 := integral_re_inner_self f
  have hnegRe : -((∫ x, inner ℂ (f x) (varP C2 w2 a0 w0 c f x)).re)
      = (∑ j : Fin m, -((∫ x, inner ℂ (f x)
          (sumField (C2 j) (w2 j) (sumField (C2 j) (w2 j) f) x)).re))
        - ((∫ x, inner ℂ (f x) (sumField a0 w0 f x)).re)
        - c * (∫ x, ‖f x‖ ^ 2) := by
    rw [hexp, hIf, neg_add, neg_add, ← Finset.sum_neg_distrib]
    ring
  
  have hc : -(c * (∫ x, ‖f x‖ ^ 2)) ≥ -(|c| * (∫ x, ‖f x‖ ^ 2)) := by
    have hmul : c * (∫ x, ‖f x‖ ^ 2) ≤ |c| * (∫ x, ‖f x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) hI
    linarith [hmul]
  have hexpK : ((1 / 2) * (∑ j : Fin m, |M j|) + (1 / 2) * |M0| + |c| + 1)
        * (∫ x, ‖f x‖ ^ 2)
      = (1 / 2) * (∑ j : Fin m, |M j|) * (∫ x, ‖f x‖ ^ 2)
        + (1 / 2) * |M0| * (∫ x, ‖f x‖ ^ 2) + |c| * (∫ x, ‖f x‖ ^ 2)
        + (∫ x, ‖f x‖ ^ 2) := by ring
  have hc' : -c * (∫ x, ‖f x‖ ^ 2) ≥ -|c| * (∫ x, ‖f x‖ ^ 2) := by
    have : c * (∫ x, ‖f x‖ ^ 2) ≤ |c| * (∫ x, ‖f x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) hI
    nlinarith [this]
  linarith [hnegRe, hA, hJ0low, hc, hc', hexpK, hI]

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {r m : ℕ}

noncomputable def energy (C2 : Fin m → Fin r → 𝓢(V, ℝ)) (w2 : Fin m → Fin r → V)
    (f : 𝓢(V, ℂ)) : ℝ :=
  (∑ j : Fin m, ∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2) + (∫ x, ‖f x‖ ^ 2)

noncomputable def testNorm (f : 𝓢(V, ℂ)) : ℝ := ∫ x, ‖f x‖ ^ 2

lemma energy_nonneg (C2 : Fin m → Fin r → 𝓢(V, ℝ)) (w2 : Fin m → Fin r → V)
    (f : 𝓢(V, ℂ)) : 0 ≤ energy C2 w2 f := by
  unfold energy
  positivity

lemma testNorm_nonneg (f : 𝓢(V, ℂ)) : 0 ≤ testNorm f := by
  unfold testNorm
  exact integral_nonneg fun x => sq_nonneg _

theorem scalar_31_to_32 {E N R D K : ℝ} (hE : 0 ≤ E) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (h31 : E ≤ K * N - R) (hR : -R ≤ D * Real.sqrt E) :
    E ≤ (2 * K + 1) * (N + D ^ 2) := by
  have hsqrt : 0 ≤ Real.sqrt E := Real.sqrt_nonneg E
  have hAM : 2 * (D * Real.sqrt E) ≤ D ^ 2 + E := by
    have h := two_mul_le_sq_add_sq D (Real.sqrt E)
    nlinarith [h, Real.sq_sqrt hE]
  have h1 : E ≤ K * N + D * Real.sqrt E := by linarith
  have h2 : D * Real.sqrt E ≤ (D ^ 2 + E) / 2 := by linarith
  have h3 : E ≤ 2 * K * N + D ^ 2 := by nlinarith [h1, h2]
  have h4 : 2 * K * N + D ^ 2 ≤ (2 * K + 1) * (N + D ^ 2) := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1) hN
    nlinarith [sq_nonneg D, hN, hK, this]
  linarith [h3, h4]

theorem estimate_3_2 (C2 : Fin m → Fin r → 𝓢(V, ℝ)) (w2 : Fin m → Fin r → V)
    (a0 : Fin r → 𝓢(V, ℝ)) (w0 : Fin r → V) (c : ℝ)
    (dual : 𝓢(V, ℂ) → ℝ)
    (hdual : ∀ g v : 𝓢(V, ℂ),
      |(∫ x, inner ℂ (v x) (g x)).re| ≤ dual g * Real.sqrt (energy C2 w2 v)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ f : 𝓢(V, ℂ),
      energy C2 w2 f ≤ C' * (testNorm f + (dual (varP C2 w2 a0 w0 c f)) ^ 2) := by
  obtain ⟨K, hK, h31⟩ := apriori_3_1_var (V := V) C2 w2 a0 w0 c
  refine ⟨2 * K + 1, by positivity, fun f => ?_⟩
  have hEeq : energy C2 w2 f
      = (∑ j : Fin m, ∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2) + (∫ x, ‖f x‖ ^ 2) := rfl
  have hNeq : testNorm f = ∫ x, ‖f x‖ ^ 2 := rfl
  have hE : 0 ≤ (∑ j : Fin m, ∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2) + (∫ x, ‖f x‖ ^ 2) := by
    positivity
  have hN : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hR : -((∫ x, inner ℂ (f x) (varP C2 w2 a0 w0 c f x)).re)
      ≤ dual (varP C2 w2 a0 w0 c f)
        * Real.sqrt ((∑ j : Fin m, ∫ x, ‖sumField (C2 j) (w2 j) f x‖ ^ 2) + (∫ x, ‖f x‖ ^ 2)) := by
    have hneg : -((∫ x, inner ℂ (f x) (varP C2 w2 a0 w0 c f x)).re)
        ≤ |(∫ x, inner ℂ (f x) (varP C2 w2 a0 w0 c f x)).re| := neg_le_abs _
    have h := hdual (varP C2 w2 a0 w0 c f) f
    rw [hEeq] at h
    exact le_trans hneg h
  have hgoal := scalar_31_to_32 hE hN hK (h31 f) hR
  simpa only [energy, testNorm] using hgoal

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def multCLM (a : V → ℝ) (ha : Function.HasTemperateGrowth a) :
    𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x => (a x : ℂ))

lemma hasTemperateGrowth_ofReal_comp {a : V → ℝ} (ha : Function.HasTemperateGrowth a) :
    Function.HasTemperateGrowth (fun x : V => (a x : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal.comp ha

lemma multCLM_apply (a : V → ℝ) (ha : Function.HasTemperateGrowth a) (f : 𝓢(V, ℂ))
    (x : V) : multCLM a ha f x = (a x : ℂ) * f x := by
  rw [multCLM, SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_ofReal_comp ha)]
  rfl

theorem multCLM_self_adjoint (a : V → ℝ) (ha : Function.HasTemperateGrowth a)
    (f g : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (multCLM a ha f x) (g x)) =
      ∫ x, inner ℂ (f x) (multCLM a ha g x) := by
  apply integral_congr_ae
  filter_upwards with x
  rw [multCLM_apply, multCLM_apply]
  rw [show (a x : ℂ) * f x = (a x : ℂ) • f x from (smul_eq_mul _ _).symm]
  rw [show (a x : ℂ) * g x = (a x : ℂ) • g x from (smul_eq_mul _ _).symm]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

noncomputable def derivCLM (v : V) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ (𝓢(V, ℂ)) v

lemma derivCLM_apply (v : V) (f : 𝓢(V, ℂ)) : derivCLM v f = ∂_{v} f := rfl

theorem derivCLM_skew_adjoint (v : V) (f g : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (derivCLM v f x) (g x)) =
      -(∫ x, inner ℂ (f x) (derivCLM v g x)) := by
  rw [derivCLM_apply, derivCLM_apply]
  exact lineDerivOp_skew_adjoint f g v

theorem derivCLM_skew_adjoint' (v : V) (f g : 𝓢(V, ℂ)) :
    (∫ x, inner ℂ (derivCLM v f x) (g x)) =
      ∫ x, inner ℂ (f x) ((-derivCLM v) g x) := by
  have h2 : (∫ x, inner ℂ (f x) ((-derivCLM v) g x)) =
      -(∫ x, inner ℂ (f x) ((derivCLM v) g x)) := by
    rw [← integral_neg]
    congr 1
    funext x
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right]
  rw [derivCLM_skew_adjoint, h2]

def IsAdjoint (A A' : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ)) : Prop :=
  ∀ f g, (∫ x, inner ℂ (A f x) (g x)) = ∫ x, inner ℂ (f x) (A' g x)

theorem IsAdjoint.comp {A A' B B' : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ)}
    (hA : IsAdjoint A A') (hB : IsAdjoint B B') : IsAdjoint (A.comp B) (B'.comp A') := by
  intro f g
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [hA (B f) g, hB f (A' g)]

noncomputable def singleVecField (a : V → ℝ) (ha : Function.HasTemperateGrowth a) (v : V) :
    𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  (multCLM a ha).comp (derivCLM v)

noncomputable def singleVecFieldAdjoint (a : V → ℝ) (ha : Function.HasTemperateGrowth a)
    (v : V) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  (-derivCLM v).comp (multCLM a ha)

theorem singleVecField_adjoint (a : V → ℝ) (ha : Function.HasTemperateGrowth a)
    (v : V) : IsAdjoint (singleVecField a ha v) (singleVecFieldAdjoint a ha v) := by
  unfold singleVecField singleVecFieldAdjoint
  exact IsAdjoint.comp (multCLM_self_adjoint a ha) (derivCLM_skew_adjoint' v)

end Hormander

open scoped BigOperators

namespace Hormander

abbrev MultiIndex (r : ℕ) := List (Fin (r + 1))

variable {r : ℕ}

noncomputable def invWeight (s : Fin (r + 1) → ℝ) (I : MultiIndex r) : ℝ :=
  (I.map fun i => (s i)⁻¹).sum

noncomputable abbrev mWeight (s : Fin (r + 1) → ℝ) (I : MultiIndex r) : ℝ := invWeight s I

noncomputable def sWeight (s : Fin (r + 1) → ℝ) (I : MultiIndex r) : ℝ :=
  (invWeight s I)⁻¹

@[simp] lemma invWeight_nil (s : Fin (r + 1) → ℝ) : invWeight s ([] : MultiIndex r) = 0 := by
  simp [invWeight]

lemma invWeight_cons (s : Fin (r + 1) → ℝ) (i : Fin (r + 1)) (I : MultiIndex r) :
    invWeight s (i :: I) = (s i)⁻¹ + invWeight s I := by
  simp [invWeight]

lemma invWeight_append (s : Fin (r + 1) → ℝ) (I J : MultiIndex r) :
    invWeight s (I ++ J) = invWeight s I + invWeight s J := by
  simp [invWeight, List.map_append, List.sum_append]

lemma invWeight_singleton (s : Fin (r + 1) → ℝ) (i : Fin (r + 1)) :
    invWeight s [i] = (s i)⁻¹ := by
  simp [invWeight]

lemma invWeight_nonneg {s : Fin (r + 1) → ℝ} (hs : ∀ i, 0 < s i) (I : MultiIndex r) :
    0 ≤ invWeight s I := by
  have h : ∀ x ∈ I.map (fun i => (s i)⁻¹), 0 ≤ x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact (inv_pos.mpr (hs i)).le
  simpa [invWeight] using List.sum_nonneg h

lemma invWeight_pos {s : Fin (r + 1) → ℝ} (hs : ∀ i, 0 < s i) {I : MultiIndex r}
    (hI : I ≠ []) : 0 < invWeight s I := by
  rcases I with _ | ⟨i, I⟩
  · exact absurd rfl hI
  · rw [invWeight_cons]
    exact add_pos_of_pos_of_nonneg (inv_pos.mpr (hs i)) (invWeight_nonneg hs I)

lemma length_le_invWeight {s : Fin (r + 1) → ℝ} (hs : ∀ i, 0 < s i) (hs1 : ∀ i, s i ≤ 1)
    (I : MultiIndex r) : (I.length : ℝ) ≤ invWeight s I := by
  have hterm : ∀ i ∈ I, (1 : ℝ) ≤ (s i)⁻¹ := by
    intro i _
    exact (one_le_inv₀ (hs i)).mpr (hs1 i)
  have hlen : (I.length : ℝ) = (I.map (fun _ => (1 : ℝ))).sum := by simp
  rw [hlen, invWeight]
  exact List.sum_le_sum (fun i hi => hterm i hi)

lemma sWeight_pos {s : Fin (r + 1) → ℝ} (hs : ∀ i, 0 < s i) {I : MultiIndex r}
    (hI : I ≠ []) : 0 < sWeight s I :=
  inv_pos.mpr (invWeight_pos hs hI)

lemma mWeight_append (s : Fin (r + 1) → ℝ) (I J : MultiIndex r) :
    mWeight s (I ++ J) = mWeight s I + mWeight s J :=
  invWeight_append s I J

variable {L : Type*} [LieRing L]

def iterBracket (X : Fin (r + 1) → L) : MultiIndex r → L
  | [] => 0
  | [i] => X i
  | i :: j :: l => ⁅X i, iterBracket X (j :: l)⁆

@[simp] lemma iterBracket_nil (X : Fin (r + 1) → L) :
    iterBracket X ([] : MultiIndex r) = 0 := by
  rw [iterBracket]

@[simp] lemma iterBracket_singleton (X : Fin (r + 1) → L) (i : Fin (r + 1)) :
    iterBracket X [i] = X i := by
  rw [iterBracket]

@[simp] lemma iterBracket_cons_cons (X : Fin (r + 1) → L) (i j : Fin (r + 1))
    (l : MultiIndex r) :
    iterBracket X (i :: j :: l) = ⁅X i, iterBracket X (j :: l)⁆ := by
  rw [iterBracket]

lemma iterBracket_eq_lie_of_ne_nil (X : Fin (r + 1) → L) {i : Fin (r + 1)}
    {I : MultiIndex r} (h : I ≠ []) :
    iterBracket X (i :: I) = ⁅X i, iterBracket X I⁆ := by
  rcases I with _ | ⟨j, l⟩
  · exact absurd rfl h
  · rw [iterBracket_cons_cons]

variable [LieAlgebra ℝ L]

noncomputable def T (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) (t : ℝ) : Submodule ℝ L :=
  Submodule.span ℝ
    {x | ∃ I : MultiIndex r, I ≠ [] ∧ t * invWeight s I ≤ 1 ∧ iterBracket X I = x}

lemma T_def_eq (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) (t : ℝ) :
    T X s t =
      Submodule.span ℝ
        {x | ∃ I : MultiIndex r, I ≠ [] ∧ t * invWeight s I ≤ 1 ∧ iterBracket X I = x} :=
  rfl

lemma T_generator_mem (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) (t : ℝ)
    (I : MultiIndex r) (hI : I ≠ []) (h : t * invWeight s I ≤ 1) :
    iterBracket X I ∈ T X s t :=
  Submodule.subset_span ⟨I, hI, h, rfl⟩

lemma T_mono (X : Fin (r + 1) → L) {s : Fin (r + 1) → ℝ} (hs : ∀ i, 0 < s i)
    {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) : T X s t₂ ≤ T X s t₁ := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨I, hI, hIH, rfl⟩
  exact T_generator_mem X s t₁ I hI
    (le_trans (mul_le_mul_of_nonneg_right h (invWeight_nonneg hs I)) hIH)

def HormanderCondition (X : Fin (r + 1) → L) : Prop :=
  Submodule.span ℝ {x : L | ∃ I : MultiIndex r, I ≠ [] ∧ iterBracket X I = x} = ⊤

def WeightedHormanderCondition (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) : Prop :=
  ∃ t, 0 < t ∧ T X s t = ⊤

noncomputable def bracketSpan (X : Fin (r + 1) → L) : Submodule ℝ L :=
  Submodule.span ℝ {x : L | ∃ I : MultiIndex r, I ≠ [] ∧ iterBracket X I = x}

lemma T_le_bracketSpan (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) (t : ℝ) :
    T X s t ≤ bracketSpan X := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨I, hI, -, rfl⟩
  exact Submodule.subset_span ⟨I, hI, rfl⟩

theorem hormanderCondition_of_weighted (X : Fin (r + 1) → L)
    (s : Fin (r + 1) → ℝ) (h : WeightedHormanderCondition X s) :
    HormanderCondition X := by
  obtain ⟨t, -, ht⟩ := h
  have hle : (⊤ : Submodule ℝ L) ≤ bracketSpan X := by
    rw [← ht]
    exact T_le_bracketSpan X s t
  exact le_antisymm le_top hle

noncomputable def standardWeight : Fin (r + 1) → ℝ :=
  fun i => if i = 0 then 1 / 2 else 1

lemma standardWeight_pos (i : Fin (r + 1)) : 0 < standardWeight (r := r) i := by
  unfold standardWeight
  split_ifs <;> norm_num

lemma standardWeight_le_one (i : Fin (r + 1)) : standardWeight (r := r) i ≤ 1 := by
  unfold standardWeight
  split_ifs <;> norm_num

lemma standardWeight_inv (i : Fin (r + 1)) :
    (standardWeight (r := r) i)⁻¹ = if i = 0 then 2 else 1 := by
  unfold standardWeight
  split_ifs <;> norm_num

lemma invWeight_standard (I : MultiIndex r) :
    invWeight standardWeight I = (I.length : ℝ) + (List.countP (fun i => decide (i = 0)) I : ℕ) := by
  induction I with
  | nil => simp [invWeight]
  | cons i I ih =>
    rw [invWeight_cons, ih, standardWeight_inv]
    by_cases h : i = 0
    · simp [h]
      ring
    · simp [h]
      ring

lemma mWeight_standard (I : MultiIndex r) :
    mWeight standardWeight I = (I.length : ℝ) + (List.countP (fun i => decide (i = 0)) I : ℕ) :=
  invWeight_standard I

lemma sWeight_standard (I : MultiIndex r) :
    sWeight standardWeight I = ((I.length : ℝ) + (List.countP (fun i => decide (i = 0)) I : ℕ))⁻¹ := by
  rw [sWeight, invWeight_standard]

def numFactors : ℕ → ℕ
  | 0 => 4
  | k + 1 => 2 + 2 * numFactors k

theorem numFactors_eq (k : ℕ) : (numFactors k : ℤ) = 3 * 2 ^ (k + 1) - 2 := by
  induction k with
  | zero => norm_num [numFactors]
  | succ k ih =>
    rw [numFactors]
    push_cast
    rw [ih]
    ring

theorem numFactors_eq' (k : ℕ) (hk : 1 ≤ k) :
    (numFactors (k - 1) : ℤ) = 3 * 2 ^ k - 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [add_comm] using numFactors_eq m

end Hormander

namespace Hormander

theorem theorem_4_3_induction {P : ℝ → Prop} {α : ℝ} (hα : 0 < α)
    (hbase : ∀ s, s ≤ α → P s)
    (hstep : ∀ s, α < s → (∀ s', s' ≤ s / 2 → P s') → P s) :
    ∀ s, P s := by
  intro s
  by_cases hs : s ≤ α
  · exact hbase s hs
  · push_neg at hs
    
    have hpos : 0 < s / α := div_pos (lt_trans hα hs) hα
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (s / α) (by norm_num : (1 : ℝ) < 2)
    have hk' : s ≤ (2 : ℝ) ^ k * α := by
      have h1 : s / α * α < (2 : ℝ) ^ k * α :=
        mul_lt_mul_of_pos_right hk hα
      rw [div_mul_cancel₀ s (ne_of_gt hα)] at h1
      exact le_of_lt h1
    
    have main : ∀ k : ℕ, ∀ s : ℝ, s ≤ (2 : ℝ) ^ k * α → P s := by
      intro k
      induction k with
      | zero =>
          intro s hs'
          apply hbase
          simpa using hs'
      | succ k ih =>
          intro s hs'
          by_cases h : s ≤ α
          · exact hbase s h
          · apply hstep s (lt_of_not_ge h)
            intro s' hs''
            apply ih s'
            have hpow : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := by ring
            rw [hpow] at hs'
            nlinarith
    exact main k s hk'

end Hormander

open scoped BigOperators

set_option maxHeartbeats 800000

namespace Hormander

variable {r : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

noncomputable def spanSet (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) (W : ℝ) :
    Submodule ℝ L :=
  Submodule.span ℝ
    {x : L | ∃ K : MultiIndex r, K ≠ [] ∧ invWeight s K = W ∧ iterBracket X K = x}

lemma spanSet_def_eq (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) (W : ℝ) :
    spanSet X s W =
      Submodule.span ℝ
        {x : L | ∃ K : MultiIndex r, K ≠ [] ∧ invWeight s K = W ∧ iterBracket X K = x} :=
  rfl

def adLin (x : L) : L →ₗ[ℝ] L where
  toFun y := ⁅x, y⁆
  map_add' y z := lie_add x y z
  map_smul' c y := lie_smul c x y

def adRightLin (y : L) : L →ₗ[ℝ] L where
  toFun x := ⁅x, y⁆
  map_add' x z := add_lie x z y
  map_smul' c x := smul_lie c x y

@[simp] lemma adLin_apply (x y : L) : adLin x y = ⁅x, y⁆ := rfl

@[simp] lemma adRightLin_apply (x y : L) : adRightLin y x = ⁅x, y⁆ := rfl

lemma spanSet_le_T (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ)
    {t W : ℝ} (h : t * W ≤ 1) : spanSet X s W ≤ T X s t := by
  rw [spanSet_def_eq, T_def_eq]
  refine Submodule.span_le.mpr ?_
  rintro x ⟨K, hK, hW, rfl⟩
  exact Submodule.subset_span ⟨K, hK, by rw [hW]; exact h, rfl⟩

lemma lie_singleton_mem_spanSet (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ)
    (i : Fin (r + 1)) {K : MultiIndex r} (hK : K ≠ []) :
    ⁅X i, iterBracket X K⁆ ∈ spanSet X s (invWeight s K + (s i)⁻¹) := by
  rw [spanSet_def_eq]
  refine Submodule.subset_span ⟨i :: K, by simp, ?_, ?_⟩
  · rw [invWeight_cons, add_comm]
  · rw [← iterBracket_eq_lie_of_ne_nil X hK]

lemma lie_mem_spanSet (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ)
    (i : Fin (r + 1)) {W : ℝ} {y : L} (hy : y ∈ spanSet X s W) :
    ⁅X i, y⁆ ∈ spanSet X s (W + (s i)⁻¹) := by
  have hle : spanSet X s W ≤ (spanSet X s (W + (s i)⁻¹)).comap (adLin (X i)) := by
    rw [spanSet_def_eq]
    refine Submodule.span_le.mpr ?_
    rintro z ⟨K, hK, hW, rfl⟩
    change ⁅X i, iterBracket X K⁆ ∈ spanSet X s (W + (s i)⁻¹)
    rw [show W + (s i)⁻¹ = invWeight s K + (s i)⁻¹ by rw [hW]]
    exact lie_singleton_mem_spanSet X s i hK
  exact hle hy

lemma lie_iterBracket_mem_spanSet (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) :
    ∀ (I J : MultiIndex r), I ≠ [] → J ≠ [] →
      ⁅iterBracket X I, iterBracket X J⁆ ∈
        spanSet X s (invWeight s I + invWeight s J) := by
  intro I
  induction I with
  | nil => intro J hI; exact absurd rfl hI
  | cons i I' ih =>
      intro J _ hJ
      cases I' with
      | nil =>
          rw [iterBracket_singleton, invWeight_singleton]
          simpa [add_comm] using lie_singleton_mem_spanSet X s i hJ
      | cons j l =>
          rw [iterBracket_cons_cons]
          have h' : ⁅⁅X i, iterBracket X (j :: l)⁆, iterBracket X J⁆ =
              ⁅X i, ⁅iterBracket X (j :: l), iterBracket X J⁆⁆ -
                ⁅iterBracket X (j :: l), ⁅X i, iterBracket X J⁆⁆ := by
            have := leibniz_lie (X i) (iterBracket X (j :: l)) (iterBracket X J)
            rw [this]
            abel
          rw [h']
          apply Submodule.sub_mem
          · have hih := ih J (by simp) hJ
            have hterm := lie_mem_spanSet X s i hih
            rw [show invWeight s (i :: j :: l) + invWeight s J =
                (invWeight s (j :: l) + invWeight s J) + (s i)⁻¹ by
              rw [invWeight_cons]; ring]
            exact hterm
          · rw [← iterBracket_eq_lie_of_ne_nil X hJ]
            have hih := ih (i :: J) (by simp) (by simp)
            rw [show invWeight s (i :: j :: l) + invWeight s J =
                invWeight s (j :: l) + invWeight s (i :: J) by
              simp only [invWeight_cons]; ring]
            exact hih

theorem lemma44 (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) (hs : ∀ i, 0 < s i)
    {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h : t₁⁻¹ + t₂⁻¹ ≤ t₃⁻¹) :
    ∀ {x y : L}, x ∈ T X s t₁ → y ∈ T X s t₂ → ⁅x, y⁆ ∈ T X s t₃ := by
  have hgen : ∀ (I : MultiIndex r), I ≠ [] → t₁ * invWeight s I ≤ 1 →
      ∀ {y : L}, y ∈ T X s t₂ → ⁅iterBracket X I, y⁆ ∈ T X s t₃ := by
    intro I hI htI y hy
    have hle : T X s t₂ ≤ (T X s t₃).comap (adLin (iterBracket X I)) := by
      rw [T_def_eq]
      refine Submodule.span_le.mpr ?_
      rintro z ⟨J, hJ, htJ, rfl⟩
      change ⁅iterBracket X I, iterBracket X J⁆ ∈ T X s t₃
      refine spanSet_le_T X s ?_ (lie_iterBracket_mem_spanSet X s I J hI hJ)
      have hI' : invWeight s I ≤ t₁⁻¹ := by
        rw [← one_div, le_div_iff₀ h₁]
        rwa [mul_comm]
      have hJ' : invWeight s J ≤ t₂⁻¹ := by
        rw [← one_div, le_div_iff₀ h₂]
        rwa [mul_comm]
      calc t₃ * (invWeight s I + invWeight s J)
          ≤ t₃ * (t₁⁻¹ + t₂⁻¹) :=
            mul_le_mul_of_nonneg_left (add_le_add hI' hJ') h₃.le
        _ ≤ t₃ * t₃⁻¹ := mul_le_mul_of_nonneg_left h h₃.le
        _ = 1 := mul_inv_cancel₀ h₃.ne'
    exact hle hy
  intro x y hx hy
  have hle : T X s t₁ ≤ (T X s t₃).comap (adRightLin y) := by
    rw [T_def_eq]
    refine Submodule.span_le.mpr ?_
    rintro z ⟨I, hI, htI, rfl⟩
    change ⁅iterBracket X I, y⁆ ∈ T X s t₃
    exact hgen I hI htI hy
  exact hle hx

theorem lemma44_set (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ) (hs : ∀ i, 0 < s i)
    {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (h : t₁⁻¹ + t₂⁻¹ ≤ t₃⁻¹) :
    Set.MapsTo (fun p : L × L => ⁅p.1, p.2⁆) (T X s t₁ ×ˢ T X s t₂) (T X s t₃) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact lemma44 X s hs h₁ h₂ h₃ h hx hy

def bracketList : List L → L
  | [] => 0
  | [x] => x
  | x :: y :: l => ⁅x, bracketList (y :: l)⁆
@[simp] lemma bracketList_singleton (x : L) : bracketList [x] = x := rfl

theorem bracketList_mem_T (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ)
    (hs : ∀ i, 0 < s i) {t : ℝ} (ht : 0 < t) :
    ∀ (l : List L), l ≠ [] → (∀ x ∈ l, x ∈ T X s t) →
      bracketList l ∈ T X s (t / (l.length : ℝ)) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x l ih =>
      intro hne hx
      cases l with
      | nil =>
          have hx' : x ∈ T X s t := hx x (by simp)
          rw [show bracketList [x] = x from rfl]
          simpa using hx'
      | cons y l' =>
          have htail_ne : (y :: l') ≠ [] := by simp
          have hn : (0 : ℝ) < ((y :: l').length : ℝ) := by
            have h : 0 < (y :: l').length := List.length_pos_of_ne_nil htail_ne
            exact_mod_cast h
          have ht2 : 0 < t / ((y :: l').length : ℝ) := div_pos ht hn
          have hn1 : (0 : ℝ) < ((y :: l').length : ℝ) + 1 := by linarith
          have ht3 : 0 < t / (((y :: l').length : ℝ) + 1) := div_pos ht hn1
          have htne : t ≠ 0 := ne_of_gt ht
          have hcond : t⁻¹ + (t / ((y :: l').length : ℝ))⁻¹ ≤
              (t / (((y :: l').length : ℝ) + 1))⁻¹ := by
            have hnne : ((y :: l').length : ℝ) ≠ 0 := ne_of_gt hn
            have hn1ne : (((y :: l').length : ℝ) + 1) ≠ 0 := ne_of_gt hn1
            field_simp
            linarith
          have hmem := lemma44 X s hs ht ht2 ht3 hcond
            (x := x) (y := bracketList (y :: l')) (hx x (by simp)) (ih htail_ne (fun z hz => hx z (by simp [hz])))
          simpa [bracketList] using hmem

end Hormander

namespace Hormander

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure SymForm (V : Type*) [AddCommGroup V] [Module ℝ V] where
  
  toFun : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  
  symm : ∀ x y : V, toFun x y = toFun y x

namespace SymForm

def q (B : SymForm V) (x : V) : ℝ := B.toFun x x

lemma q_neg (B : SymForm V) (x : V) : B.q (-x) = B.q x := by
  simp [q]

lemma q_smul (B : SymForm V) (c : ℝ) (x : V) : B.q (c • x) = c ^ 2 * B.q x := by
  simp [q]
  ring

lemma q_add_smul (B : SymForm V) (x v : V) (t : ℝ) :
    B.q (x + t • v) = B.q x + 2 * t * B.toFun x v + t ^ 2 * B.q v := by
  simp only [q, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [B.symm v x]
  ring

lemma continuous_q_line (B : SymForm V) (x v : V) :
    Continuous fun t : ℝ => B.q (x + t • v) := by
  have h : (fun t : ℝ => B.q (x + t • v)) =
      fun t => B.q x + 2 * t * B.toFun x v + t ^ 2 * B.q v := by
    funext t
    exact B.q_add_smul x v t
  rw [h]
  continuity

def HasNonzeroGradient (B : SymForm V) (x : V) : Prop := ∃ v : V, B.toFun x v ≠ 0

def PosSemidef (B : SymForm V) : Prop := ∀ x : V, 0 ≤ B.q x

def NegSemidef (B : SymForm V) : Prop := ∀ x : V, B.q x ≤ 0

def Semidef (B : SymForm V) : Prop := B.PosSemidef ∨ B.NegSemidef

def HasSimpleZero (B : SymForm V) : Prop :=
  ∃ ζ : V, ζ ≠ 0 ∧ B.q ζ = 0 ∧ B.HasNonzeroGradient ζ

lemma not_semidef_iff (B : SymForm V) :
    ¬B.Semidef ↔ (∃ x, B.q x < 0) ∧ (∃ y, 0 < B.q y) := by
  constructor
  · intro h
    rw [Semidef, PosSemidef, NegSemidef] at h
    push_neg at h
    exact h
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ (hpos | hneg)
    · exact absurd (hpos x) (not_le.mpr hx)
    · exact absurd (hneg y) (not_le.mpr hy)

theorem hasSimpleZero_of_not_semidef (B : SymForm V) (h : ¬B.Semidef) :
    B.HasSimpleZero := by
  obtain ⟨⟨ξ, hξ⟩, ⟨η, hη⟩⟩ := B.not_semidef_iff.mp h
  
  set v : V := η - ξ with hv
  have hf0 : B.q (ξ + (0 : ℝ) • v) < 0 := by simpa using hξ
  have hf1 : 0 < B.q (ξ + (1 : ℝ) • v) := by
    have h1 : ξ + (1 : ℝ) • v = η := by
      rw [one_smul]
      simp [v]
    rw [h1]
    exact hη
  have hcont : ContinuousOn (fun t : ℝ => B.q (ξ + t • v)) (Set.Icc 0 1) :=
    (B.continuous_q_line ξ v).continuousOn
  have himage : (0 : ℝ) ∈ (fun t : ℝ => B.q (ξ + t • v)) '' Set.Icc (0 : ℝ) 1 := by
    have hsub : Set.Icc (B.q (ξ + (0 : ℝ) • v)) (B.q (ξ + (1 : ℝ) • v)) ⊆
        (fun t : ℝ => B.q (ξ + t • v)) '' Set.Icc (0 : ℝ) 1 :=
      intermediate_value_Icc (by norm_num) hcont
    exact hsub ⟨hf0.le, hf1.le⟩
  obtain ⟨t, ht, hft⟩ := himage
  change B.q (ξ + t • v) = 0 at hft
  rw [Set.mem_Icc] at ht
  have ht0 : 0 < t := by
    by_contra hle
    push_neg at hle
    have ht_eq : t = 0 := le_antisymm hle ht.1
    have hzero : B.q (ξ + t • v) = B.q (ξ + (0 : ℝ) • v) := by rw [ht_eq]
    linarith [hf0, hzero ▸ hft]
  have ht1 : t < 1 := by
    by_contra hle
    push_neg at hle
    have ht_eq : t = 1 := le_antisymm ht.2 hle
    have hone : B.q (ξ + t • v) = B.q (ξ + (1 : ℝ) • v) := by rw [ht_eq]
    linarith [hf1, hone ▸ hft]
  have hζ0 : ξ + t • v ≠ 0 := by
    intro hz
    have ht_ne : (t : ℝ) ≠ 0 := ne_of_gt ht0
    have hsum : t • η + (1 - t) • ξ = 0 := by
      have h' : ξ + t • v = (1 - t) • ξ + t • η := by rw [hv]; module
      rw [h'] at hz
      rw [add_comm]
      exact hz
    have hη_eq : η = (-((1 - t) / t)) • ξ := by
      have h2 : t • η = -((1 - t) • ξ) := by
        rw [eq_neg_iff_add_eq_zero]
        exact hsum
      calc η = t⁻¹ • (t • η) := by rw [smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
        _ = t⁻¹ • (-((1 - t) • ξ)) := by rw [h2]
        _ = (-((1 - t) / t)) • ξ := by
              rw [smul_neg, smul_smul, div_eq_mul_inv, mul_comm, neg_smul]
    have hqη : B.q η = ((1 - t) / t) ^ 2 * B.q ξ := by
      rw [hη_eq, B.q_smul]
      ring
    have hsq : 0 ≤ ((1 - t) / t) ^ 2 := sq_nonneg _
    nlinarith [hξ, hη, hqη, hsq]
  refine ⟨ξ + t • v, hζ0, hft, ?_⟩
  unfold HasNonzeroGradient
  by_contra hgrad
  push Not at hgrad
  
  have hshift : ∀ w : V, B.q (ξ + t • v + w) = B.q w := by
    intro w
    have h := B.q_add_smul (ξ + t • v) w 1
    simp only [one_smul, one_pow, mul_one] at h
    rw [h]
    have hzw : B.toFun (ξ + t • v) w = 0 := hgrad w
    rw [hft, hzw]
    ring
  have hη' : B.q η = B.q (η - (ξ + t • v)) := by
    have h' := hshift (η - (ξ + t • v))
    rw [show ξ + t • v + (η - (ξ + t • v)) = η by abel] at h'
    exact h'
  have hξ' : B.q ξ = B.q (ξ - (ξ + t • v)) := by
    have h' := hshift (ξ - (ξ + t • v))
    rw [show ξ + t • v + (ξ - (ξ + t • v)) = ξ by abel] at h'
    exact h'
  have e1 : η - (ξ + t • v) = (1 - t) • v := by rw [hv]; module
  have e2 : ξ - (ξ + t • v) = (-t) • v := by rw [hv]; module
  have hn : B.q η = (1 - t) ^ 2 * B.q v := by rw [hη', e1, B.q_smul]
  have hl : B.q ξ = (-t) ^ 2 * B.q v := by rw [hξ', e2, B.q_smul]
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have hqpos : 0 < B.q v := by
    have hsq : (0 : ℝ) < (1 - t) ^ 2 := pow_pos h1t 2
    by_contra hle
    push_neg at hle
    have : (1 - t) ^ 2 * B.q v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsq.le hle
    linarith [hn, hη]
  have hqneg : B.q v < 0 := by
    have hsq : (0 : ℝ) < (-t) ^ 2 := by
      rw [show (-t) ^ 2 = t ^ 2 by ring]
      exact pow_pos ht0 2
    by_contra hle
    push_neg at hle
    have : 0 ≤ (-t) ^ 2 * B.q v := mul_nonneg hsq.le hle
    linarith [hl, hξ]
  linarith

end SymForm

section Symbol

variable {n r : ℕ}

def symbolOf (ℓ : Fin r → (Fin n → ℝ) →ₗ[ℝ] ℝ) (ξ : Fin n → ℝ) : ℝ :=
  ∑ j : Fin r, (ℓ j ξ) ^ 2

theorem symbolOf_nonneg (ℓ : Fin r → (Fin n → ℝ) →ₗ[ℝ] ℝ) (ξ : Fin n → ℝ) :
    0 ≤ symbolOf ℓ ξ := by
  unfold symbolOf
  exact Finset.sum_nonneg fun j _ => sq_nonneg _

def sumOfSquaresForm (ℓ : Fin r → (Fin n → ℝ) →ₗ[ℝ] ℝ) : SymForm (Fin n → ℝ) where
  toFun := LinearMap.mk₂ ℝ (fun ξ y => ∑ j : Fin r, (ℓ j ξ) * (ℓ j y))
    (by
      intro a b y
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_add]
      ring)
    (by
      intro c a y
      rw [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul]
      ring)
    (by
      intro a b c
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_add]
      ring)
    (by
      intro c a b
      rw [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul]
      ring)
  symm := by
    intro x y
    change (∑ j : Fin r, (ℓ j x) * (ℓ j y)) = ∑ j : Fin r, (ℓ j y) * (ℓ j x)
    exact Finset.sum_congr rfl fun j _ => mul_comm (ℓ j x) (ℓ j y)

lemma sumOfSquaresForm_q (ℓ : Fin r → (Fin n → ℝ) →ₗ[ℝ] ℝ) (ξ : Fin n → ℝ) :
    (sumOfSquaresForm ℓ).q ξ = symbolOf ℓ ξ := by
  change (∑ j : Fin r, (ℓ j ξ) * (ℓ j ξ)) = symbolOf ℓ ξ
  simp only [symbolOf]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sumOfSquares_posSemidef (ℓ : Fin r → (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (sumOfSquaresForm ℓ).PosSemidef := by
  intro ξ
  rw [sumOfSquaresForm_q]
  exact symbolOf_nonneg ℓ ξ

end Symbol

end Hormander

open scoped RealInnerProductSpace

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def IsInvariantUnder (B : V →ₗ[ℝ] V) (W : Submodule ℝ V) : Prop :=
  ∀ x ∈ W, B x ∈ W

def HasInvariantSubspaceInKernel (A B : V →ₗ[ℝ] V) : Prop :=
  ∃ W : Submodule ℝ V, W ≠ ⊥ ∧ W ≤ A.ker ∧ IsInvariantUnder B W

def BracketGeneratedSpan (C B : V →ₗ[ℝ] V) : Submodule ℝ V :=
  Submodule.span ℝ {x : V | ∃ (k : ℕ) (v : V), x = (LinearMap.adjoint B ^ k) (C v)}

lemma adjoint_pow (B : V →ₗ[ℝ] V) (k : ℕ) :
    LinearMap.adjoint (B ^ k) = (LinearMap.adjoint B) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ']
      change LinearMap.adjoint ((B ^ k).comp B) =
        LinearMap.adjoint B * (LinearMap.adjoint B) ^ k
      rw [LinearMap.adjoint_comp, ih]
      rfl

lemma ker_comp_adjoint (C : V →ₗ[ℝ] V) :
    LinearMap.ker (C.comp (LinearMap.adjoint C)) = LinearMap.ker (LinearMap.adjoint C) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have h2 : ⟪LinearMap.adjoint C x, LinearMap.adjoint C x⟫ = 0 := by
      rw [LinearMap.adjoint_inner_right C (LinearMap.adjoint C x) x]
      show ⟪C ((LinearMap.adjoint C) x), x⟫ = 0
      rw [show C ((LinearMap.adjoint C) x) = 0 from h]
      simp
    exact inner_self_eq_zero.mp h2
  · intro h
    simp [h]

omit [FiniteDimensional ℝ V] in

lemma orthogonal_top_eq_bot : (⊤ : Submodule ℝ V)ᗮ = ⊥ := by
  ext x
  constructor
  · intro hx
    rw [Submodule.mem_bot]
    have hxx : ⟪x, x⟫ = 0 := (Submodule.mem_orthogonal ⊤ x).mp hx x (by simp)
    exact inner_self_eq_zero.mp hxx
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [Submodule.mem_orthogonal]
    intro u hu
    simp [hx]

omit [FiniteDimensional ℝ V] in

lemma orthogonal_bot_eq_top : (⊥ : Submodule ℝ V)ᗮ = ⊤ := by
  ext x
  rw [Submodule.mem_orthogonal]
  simp

lemma apply_comp_adjoint_iterate_of_mem_orthogonal (C B : V →ₗ[ℝ] V) {S : Submodule ℝ V}
    {ξ : V} (hξ : ξ ∈ Sᗮ)
    (hC : ∀ (m : ℕ) (v : V), (LinearMap.adjoint B ^ m) (C v) ∈ S) (k : ℕ) :
    (C.comp (LinearMap.adjoint C)) ((B ^ k) ξ) = 0 := by
  have hker : (B ^ k) ξ ∈ LinearMap.ker (LinearMap.adjoint C) := by
    rw [← LinearMap.orthogonal_range C, Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hw
    have h0 : ⟪(LinearMap.adjoint B ^ k) (C v), ξ⟫ = 0 := by
      rw [Submodule.mem_orthogonal] at hξ
      exact hξ _ (hC k v)
    rw [← LinearMap.adjoint_inner_left (B ^ k) ξ (C v), adjoint_pow]
    exact h0
  rw [LinearMap.mem_ker] at hker
  simp [hker]

theorem bracket_span_eq_top_iff_no_invariant_subspace (C B : V →ₗ[ℝ] V) :
    BracketGeneratedSpan C B = ⊤ ↔
      ¬ HasInvariantSubspaceInKernel (C.comp (LinearMap.adjoint C)) B := by
  constructor
  · 
    intro hspan ⟨W, hWne, hWker, hWinv⟩
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hWne
    have hSle : BracketGeneratedSpan C B ≤ (Submodule.span ℝ {w})ᗮ := by
      rw [BracketGeneratedSpan, Submodule.span_le]
      rintro x ⟨k, v, rfl⟩
      refine (Submodule.mem_orthogonal (Submodule.span ℝ {w}) _).mpr ?_
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      rw [inner_smul_left]
      have hzero : ⟪w, (LinearMap.adjoint B ^ k) (C v)⟫ = 0 := by
        rw [← adjoint_pow, LinearMap.adjoint_inner_right (B ^ k) w (C v)]
        have hmem : (B ^ k) w ∈ W := by
          induction k with
          | zero => simpa using hwW
          | succ k ih => simpa [pow_succ'] using hWinv _ ih
        have hker : (B ^ k) w ∈ LinearMap.ker (LinearMap.adjoint C) := by
          have := hWker hmem
          rwa [ker_comp_adjoint] at this
        rw [LinearMap.mem_ker] at hker
        rw [← LinearMap.adjoint_inner_left C v ((B ^ k) w), hker]
        simp
      simp [hzero]
    have hw_orth : w ∈ (BracketGeneratedSpan C B)ᗮ := by
      refine (Submodule.mem_orthogonal _ _).mpr ?_
      intro s hs
      have h1 := hSle hs
      have h2 := (Submodule.mem_orthogonal (Submodule.span ℝ {w}) s).mp h1 w
        (Submodule.subset_span rfl)
      rwa [real_inner_comm]
    
    rw [hspan, orthogonal_top_eq_bot, Submodule.mem_bot] at hw_orth
    exact hw0 hw_orth
  · 
    intro hno
    by_contra hspan
    have horthne : (BracketGeneratedSpan C B)ᗮ ≠ ⊥ := by
      intro hbot
      apply hspan
      have htop : (BracketGeneratedSpan C B)ᗮᗮ = (⊤ : Submodule ℝ V) := by
        rw [hbot, orthogonal_bot_eq_top]
      rw [Submodule.orthogonal_orthogonal] at htop
      exact htop
    obtain ⟨ξ, hξS, hξ0⟩ := (Submodule.ne_bot_iff _).mp horthne
    
    set W : Submodule ℝ V := Submodule.span ℝ (Set.range fun k : ℕ => (B ^ k) ξ) with hWdef
    have hξW : ξ ∈ W := by
      rw [hWdef]
      exact Submodule.subset_span ⟨0, by simp⟩
    have hWne : W ≠ ⊥ := (Submodule.ne_bot_iff W).mpr ⟨ξ, hξW, hξ0⟩
    have hWinv : IsInvariantUnder B W := by
      intro x hx
      have hle : W ≤ W.comap B := by
        rw [hWdef, Submodule.span_le]
        rintro x ⟨k, rfl⟩
        change B ((B ^ k) ξ) ∈ Submodule.span ℝ (Set.range fun k => (B ^ k) ξ)
        exact Submodule.subset_span ⟨k + 1, by
          show (B ^ (k + 1)) ξ = B ((B ^ k) ξ)
          rw [pow_succ']
          rfl⟩
      exact hle hx
    have hWker : W ≤ (C.comp (LinearMap.adjoint C)).ker := by
      rw [hWdef, Submodule.span_le]
      rintro x ⟨k, rfl⟩
      exact apply_comp_adjoint_iterate_of_mem_orthogonal C B hξS
        (fun m v => Submodule.subset_span ⟨m, v, rfl⟩) k
    exact hno ⟨W, hWne, hWker, hWinv⟩

end Hormander

open scoped ContDiff Topology

namespace Hormander

variable {n : ℕ}

def SmoothAt (u : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : Prop :=
  ContDiffAt ℝ ω u x

def SmoothSet (u : (Fin n → ℝ) → ℂ) : Set (Fin n → ℝ) := {x | SmoothAt u x}

def SingSupp (u : (Fin n → ℝ) → ℂ) : Set (Fin n → ℝ) := {x | ¬ SmoothAt u x}

theorem isOpen_smoothSet (u : (Fin n → ℝ) → ℂ) : IsOpen (SmoothSet u) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change SmoothAt u x at hx
  have hev : ∀ᶠ y in 𝓝 x, SmoothAt u y := hx.eventually (by simp)
  exact hev

theorem isClosed_singSupp (u : (Fin n → ℝ) → ℂ) : IsClosed (SingSupp u) :=
  (isOpen_smoothSet u).isClosed_compl

def IsHypoelliptic (P : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ)) : Prop :=
  ∀ u, SingSupp u ⊆ SingSupp (P u)

lemma isHypoelliptic_iff (P : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ)) :
    IsHypoelliptic P ↔ ∀ u, SingSupp u ⊆ SingSupp (P u) := Iff.rfl

theorem isHypoelliptic_iff_smooth (P : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ)) :
    IsHypoelliptic P ↔ ∀ u x, SmoothAt (P u) x → SmoothAt u x := by
  constructor
  · intro h u x hx
    by_contra h'
    exact h u h' hx
  · intro h u x hx hx'
    exact hx (h u x hx')

def Theorem21Statement {n : ℕ}
    (P : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ)) (q : SymForm (Fin n → ℝ)) : Prop :=
  q.HasSimpleZero → ¬ IsHypoelliptic P

theorem corollary_2_2 {n : ℕ}
    {P : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ)} {q : SymForm (Fin n → ℝ)}
    (h21 : Theorem21Statement P q) (hh : IsHypoelliptic P) : q.Semidef := by
  by_contra h
  exact h21 (SymForm.hasSimpleZero_of_not_semidef q h) hh

theorem hypoelliptic_implies_semidef {n : ℕ}
    {P : ((Fin n → ℝ) → ℂ) → ((Fin n → ℝ) → ℂ)} {q : SymForm (Fin n → ℝ)}
    (h21 : Theorem21Statement P q) : IsHypoelliptic P → q.Semidef :=
  fun hh => corollary_2_2 h21 hh

section Chain

variable {r : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]

theorem theorem43_implies_theorem11 (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ)
    (h : WeightedHormanderCondition X s) : HormanderCondition X :=
  hormanderCondition_of_weighted X s h

theorem lemma_4_4 (X : Fin (r + 1) → L) (s : Fin (r + 1) → ℝ)
    (hs : ∀ i, 0 < s i) {t₁ t₂ t₃ : ℝ}
    (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃) (h : t₁⁻¹ + t₂⁻¹ ≤ t₃⁻¹) :
    ∀ {x y : L}, x ∈ T X s t₁ → y ∈ T X s t₂ → ⁅x, y⁆ ∈ T X s t₃ :=
  lemma44 X s hs h₁ h₂ h₃ h

end Chain

section Criterion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem criterion_1_2 (C B : V →ₗ[ℝ] V) :
    BracketGeneratedSpan C B = ⊤ ↔
      ¬ HasInvariantSubspaceInKernel (C.comp (LinearMap.adjoint C)) B :=
  bracket_span_eq_top_iff_no_invariant_subspace C B

end Criterion

end Hormander

open scoped BigOperators

set_option maxHeartbeats 400000

namespace Hormander

section Semi

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def semiBr (φ : V →ₗ[ℝ] V) (p q : V × ℝ) : V × ℝ :=
  (p.2 • φ q.1 - q.2 • φ p.1, 0)

@[simp] lemma semiBr_fst (φ : V →ₗ[ℝ] V) (p q : V × ℝ) :
    (semiBr φ p q).1 = p.2 • φ q.1 - q.2 • φ p.1 := rfl

@[simp] lemma semiBr_snd (φ : V →ₗ[ℝ] V) (p q : V × ℝ) :
    (semiBr φ p q).2 = 0 := rfl

lemma semiBr_add_left (φ : V →ₗ[ℝ] V) (p q r : V × ℝ) :
    semiBr φ (p + q) r = semiBr φ p r + semiBr φ q r := by
  ext <;> simp [semiBr, add_smul]; abel

lemma semiBr_smul_left (φ : V →ₗ[ℝ] V) (c : ℝ) (p q : V × ℝ) :
    semiBr φ (c • p) q = c • semiBr φ p q := by
  ext <;> simp [semiBr, smul_add, smul_sub, smul_smul, add_smul]; module

lemma semiBr_add_right (φ : V →ₗ[ℝ] V) (p q r : V × ℝ) :
    semiBr φ p (q + r) = semiBr φ p q + semiBr φ p r := by
  ext
  · show p.2 • φ (q + r).1 - (q + r).2 • φ p.1
      = (p.2 • φ q.1 - q.2 • φ p.1) + (p.2 • φ r.1 - r.2 • φ p.1)
    simp only [Prod.fst_add, Prod.snd_add, map_add, smul_add, add_smul]
    module
  · simp [semiBr]

lemma semiBr_smul_right (φ : V →ₗ[ℝ] V) (c : ℝ) (p q : V × ℝ) :
    semiBr φ p (c • q) = c • semiBr φ p q := by
  ext <;> simp [semiBr, smul_add, smul_sub, smul_smul, add_smul]; module

lemma semiBr_zero_right (φ : V →ₗ[ℝ] V) (p : V × ℝ) : semiBr φ p 0 = 0 := by
  simp [semiBr]

lemma semiBr_zero_left (φ : V →ₗ[ℝ] V) (q : V × ℝ) : semiBr φ 0 q = 0 := by
  simp [semiBr]

def driftGen : V × ℝ := (0, 1)

def constGen (c : V) : V × ℝ := (c, 0)

@[simp] lemma driftGen_fst : (driftGen (V := V)).1 = 0 := rfl
@[simp] lemma driftGen_snd : (driftGen (V := V)).2 = 1 := rfl
@[simp] lemma constGen_fst (c : V) : (constGen c).1 = c := rfl
@[simp] lemma constGen_snd (c : V) : (constGen c).2 = 0 := rfl

lemma semiBr_drift_const (φ : V →ₗ[ℝ] V) (c : V) :
    semiBr φ driftGen (constGen c) = constGen (φ c) := by
  ext <;> simp [semiBr, driftGen, constGen]

lemma semiBr_const_drift (φ : V →ₗ[ℝ] V) (c : V) :
    semiBr φ (constGen c) driftGen = constGen (-(φ c)) := by
  ext <;> simp [semiBr, driftGen, constGen]

lemma semiBr_const_const (φ : V →ₗ[ℝ] V) (c d : V) :
    semiBr φ (constGen c) (constGen d) = 0 := by
  ext <;> simp [semiBr, constGen]

def modelGen (φ : V →ₗ[ℝ] V) (c : Fin (r + 1) → V) : Fin (r + 1) → V × ℝ :=
  fun i => if i = 0 then driftGen else constGen (c i)

@[simp] lemma modelGen_zero (φ : V →ₗ[ℝ] V) (c : Fin (r + 1) → V) :
    modelGen φ c 0 = driftGen := by
  simp [modelGen]

lemma modelGen_ne_zero (φ : V →ₗ[ℝ] V) (c : Fin (r + 1) → V) {i : Fin (r + 1)}
    (hi : i ≠ 0) : modelGen φ c i = constGen (c i) := by
  simp [modelGen, hi]

end Semi

section Iter

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}

def iterBracketSemi (φ : V →ₗ[ℝ] V) (X : Fin (r + 1) → V × ℝ) : MultiIndex r → V × ℝ
  | [] => 0
  | [i] => X i
  | i :: j :: l => semiBr φ (X i) (iterBracketSemi φ X (j :: l))

@[simp] lemma iterBracketSemi_nil (φ : V →ₗ[ℝ] V) (X : Fin (r + 1) → V × ℝ) :
    iterBracketSemi φ X ([] : MultiIndex r) = 0 := by
  rw [iterBracketSemi]

@[simp] lemma iterBracketSemi_singleton (φ : V →ₗ[ℝ] V) (X : Fin (r + 1) → V × ℝ)
    (i : Fin (r + 1)) : iterBracketSemi φ X [i] = X i := by
  rw [iterBracketSemi]

@[simp] lemma iterBracketSemi_cons_cons (φ : V →ₗ[ℝ] V) (X : Fin (r + 1) → V × ℝ)
    (i j : Fin (r + 1)) (l : MultiIndex r) :
    iterBracketSemi φ X (i :: j :: l) = semiBr φ (X i) (iterBracketSemi φ X (j :: l)) := by
  rw [iterBracketSemi]

lemma iterBracketSemi_cons_of_ne_nil (φ : V →ₗ[ℝ] V) (X : Fin (r + 1) → V × ℝ)
    {i : Fin (r + 1)} {I : MultiIndex r} (h : I ≠ []) :
    iterBracketSemi φ X (i :: I) = semiBr φ (X i) (iterBracketSemi φ X I) := by
  rcases I with _ | ⟨j, l⟩
  · exact absurd rfl h
  · rw [iterBracketSemi_cons_cons]

lemma iterBracketSemi_replicate (φ : V →ₗ[ℝ] V) (c : Fin (r + 1) → V) (hc0 : c 0 = 0)
    {j : Fin (r + 1)} (hj : j ≠ 0) (k : ℕ) :
    iterBracketSemi φ (modelGen φ c) (List.replicate k (0 : Fin (r + 1)) ++ [j]) =
      constGen ((φ ^ k) (c j)) := by
  induction k with
  | zero =>
      simp [modelGen, hj]
  | succ k ih =>
      have hrep : List.replicate (k + 1) (0 : Fin (r + 1)) ++ [j] =
          0 :: (List.replicate k (0 : Fin (r + 1)) ++ [j]) := by
        rw [List.replicate_succ]
        rfl
      rw [hrep, iterBracketSemi_cons_of_ne_nil _ _ (by simp), ih, modelGen_zero,
        semiBr_drift_const, pow_succ']
      rfl

end Iter

end Hormander

namespace Hormander

open scoped BigOperators

section ModelSpan

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}

def constGenLin : V →ₗ[ℝ] (V × ℝ) where
  toFun := constGen
  map_add' a b := by ext <;> simp [constGen]
  map_smul' c a := by ext <;> simp [constGen]

@[simp] lemma constGenLin_apply (c : V) : constGenLin c = constGen c := rfl

noncomputable def bracketSpanSemi (φ : V →ₗ[ℝ] V) (X : Fin (r + 1) → V × ℝ) :
    Submodule ℝ (V × ℝ) :=
  Submodule.span ℝ {x : V × ℝ | ∃ I : MultiIndex r, I ≠ [] ∧ iterBracketSemi φ X I = x}

noncomputable def ModelSpan (φ : V →ₗ[ℝ] V) (c : Fin (r + 1) → V) : Submodule ℝ V :=
  Submodule.span ℝ {x : V | ∃ (k : ℕ) (j : Fin (r + 1)), x = (φ ^ k) (c j)}

lemma constGen_pow_mem_bracketSpanSemi (φ : V →ₗ[ℝ] V) (c : Fin (r + 1) → V)
    (hc0 : c 0 = 0) (k : ℕ) (j : Fin (r + 1)) :
    constGen ((φ ^ k) (c j)) ∈ bracketSpanSemi φ (modelGen φ c) := by
  by_cases hj : j = 0
  · subst hj
    rw [hc0]
    simp only [map_zero, constGen]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span
      ⟨List.replicate k (0 : Fin (r + 1)) ++ [j], by simp,
        iterBracketSemi_replicate φ c hc0 hj k⟩

theorem bracketSpanSemi_eq_top_of_modelSpan (φ : V →ₗ[ℝ] V) (c : Fin (r + 1) → V)
    (hc0 : c 0 = 0) (h : ModelSpan φ c = ⊤) :
    bracketSpanSemi φ (modelGen φ c) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  
  have hdrift : driftGen ∈ bracketSpanSemi φ (modelGen φ c) :=
    Submodule.subset_span ⟨[(0 : Fin (r + 1))], by simp, by simp⟩
  have hp : p = constGen p.1 + p.2 • driftGen := by
    ext <;> simp [constGen, driftGen]
  rw [hp]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ hdrift)
  
  have hmem : p.1 ∈ ModelSpan φ c := by rw [h]; exact Submodule.mem_top
  have hle : Submodule.map constGenLin (ModelSpan φ c) ≤ bracketSpanSemi φ (modelGen φ c) := by
    rw [ModelSpan, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro x ⟨y, ⟨k, j, rfl⟩, rfl⟩
    simpa using constGen_pow_mem_bracketSpanSemi φ c hc0 k j
  exact hle (Submodule.mem_map_of_mem hmem)

end ModelSpan

section Kolmogorov

def e0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

def e1 : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

def φK : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := fun i => if i = 0 then 0 else v 0
  map_add' a b := by
    funext i
    fin_cases i <;> simp
  map_smul' c a := by
    funext i
    fin_cases i <;> simp

lemma φK_apply (v : Fin 2 → ℝ) : φK v = fun i => if i = 0 then 0 else v 0 := rfl

lemma φK_e0 : φK e0 = e1 := by
  funext i
  fin_cases i <;> simp [φK, e0, e1]

def cK : Fin 2 → (Fin 2 → ℝ) := fun i => if i = 0 then 0 else e0

lemma cK_zero : cK 0 = 0 := by simp [cK]

def XK : Fin 2 → (Fin 2 → ℝ) × ℝ := modelGen φK cK

lemma XK_zero : XK 0 = driftGen := by
  simp [XK]

lemma XK_one : XK 1 = constGen e0 := by
  simp [XK, modelGen, cK, Fin.isValue]

lemma kolmogorov_bracket_01 : semiBr φK (XK 0) (XK 1) = constGen e1 := by
  rw [XK_zero, XK_one, semiBr_drift_const, φK_e0]

lemma kolmogorov_bracket_10 : semiBr φK (XK 1) (XK 0) = constGen (-e1) := by
  rw [XK_one, XK_zero, semiBr_const_drift, φK_e0]

lemma span_e0_e1 : Submodule.span ℝ ({e0, e1} : Set (Fin 2 → ℝ)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = (v 0) • e0 + (v 1) • e1 := by
    funext i
    fin_cases i <;> simp [e0, e1]
  rw [hv]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span (by simp)
  · exact Submodule.subset_span (by simp)

theorem kolmogorov_hormander : bracketSpanSemi φK XK = ⊤ := by
  
  have hspan : ModelSpan φK cK = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = (v 0) • e0 + (v 1) • e1 := by
      funext i
      fin_cases i <;> simp [e0, e1]
    have h0 : e0 ∈ ModelSpan φK cK := by
      exact Submodule.subset_span ⟨0, 1, by simp [cK]⟩
    have h1 : e1 ∈ ModelSpan φK cK := by
      refine Submodule.subset_span ⟨1, 1, ?_⟩
      simp [cK, φK_e0]
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  exact bracketSpanSemi_eq_top_of_modelSpan φK cK cK_zero hspan

end Kolmogorov

end Hormander

open scoped FourierTransform LineDeriv ComplexInnerProductSpace
open MeasureTheory SchwartzMap LineDeriv

set_option maxHeartbeats 800000

namespace Hormander

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def besselWeight (s : ℝ) (ξ : V) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2)

lemma besselWeight_growth (s : ℝ) : Function.HasTemperateGrowth (besselWeight (V := V) s) :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := V) (s / 2)

noncomputable def sobWeighted (s : ℝ) (f : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ (besselWeight s) f

lemma sobWeighted_apply (s : ℝ) (f : 𝓢(V, ℂ)) (ξ : V) :
    sobWeighted s f ξ = ((besselWeight s ξ : ℂ)) * f ξ := by
  rw [sobWeighted, SchwartzMap.smulLeftCLM_apply_apply (besselWeight_growth s)]
  rw [Complex.real_smul]

lemma sobWeighted_zero (f : 𝓢(V, ℂ)) : sobWeighted 0 f = f := by
  ext ξ
  rw [sobWeighted, SchwartzMap.smulLeftCLM_apply_apply (besselWeight_growth 0)]
  have h1 : besselWeight (V := V) 0 ξ = 1 := by
    unfold besselWeight
    simp
  rw [h1, Complex.real_smul]
  simp

noncomputable def sobNorm (s : ℝ) (f : 𝓢(V, ℂ)) : ℝ :=
  ‖(sobWeighted s (𝓕 f)).toLp 2‖

theorem sobNorm_zero (f : 𝓢(V, ℂ)) : sobNorm 0 f = ‖f.toLp 2‖ := by
  unfold sobNorm
  rw [sobWeighted_zero]
  exact SchwartzMap.norm_fourier_toL2_eq f

lemma derivMultiplier_growth (s : ℝ) (v : V) :
    Function.HasTemperateGrowth
      (fun ξ : V => besselWeight s ξ * (2 * Real.pi * inner ℝ ξ v)) := by
  have h1 := besselWeight_growth (V := V) s
  have h2 : Function.HasTemperateGrowth (fun ξ : V => 2 * Real.pi * inner ℝ ξ v) := by
    have hc : Function.HasTemperateGrowth (fun _ : V => (2 * Real.pi : ℝ)) :=
      Function.HasTemperateGrowth.const _
    have h2 : Function.HasTemperateGrowth
        ((fun _ : V => (2 * Real.pi : ℝ)) * fun ξ => inner ℝ ξ v) :=
      hc.mul (hasTemperateGrowth_inner v)
    have h3 : ((fun _ : V => (2 * Real.pi : ℝ)) * fun ξ => inner ℝ ξ v) =
        fun ξ => 2 * Real.pi * inner ℝ ξ v := by
      funext ξ
      rfl
    rwa [h3] at h2
  exact h1.mul h2

theorem sobNorm_deriv (s : ℝ) (v : V) (f : 𝓢(V, ℂ)) :
    sobNorm s (∂_{v} f) =
      ‖(SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ
          (fun ξ : V => besselWeight s ξ * (2 * Real.pi * inner ℝ ξ v))
          (Complex.I • (𝓕 f))).toLp 2‖ := by
  have hfun : sobWeighted s (𝓕 (∂_{v} f)) =
      SchwartzMap.smulLeftCLM (𝕜 := ℝ) ℂ
        (fun ξ : V => besselWeight s ξ * (2 * Real.pi * inner ℝ ξ v))
        (Complex.I • (𝓕 f)) := by
    ext ξ
    rw [sobWeighted_apply,
      SchwartzMap.smulLeftCLM_apply_apply (derivMultiplier_growth s v),
      fourier_lineDerivOp_apply]
    
    simp only [SchwartzMap.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  unfold sobNorm
  rw [hfun]

end Hormander
