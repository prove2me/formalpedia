-- Prove2me | Definitions.hex_4f.hex_c8.Def_CapacityGap_FrozenAdmissibilityModel
-- name    : CapacityGap_FrozenAdmissibilityModel
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-03T18:25:15.347172+00:00
-- url     : https://prove2.me/theorems/4fc8a445-facc-5da4-8731-b1e5d7e54ec9
-- title:
--   Admissibility and the fixed-pair rate bounds in bits
-- statement:
--   This model specifies the distribution of alternating forms, the admissibility conditions, and the two channels and all-blocklength rate inequalities in the frozen challenge.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/verification/SMSeparationBitsChallenge.lean

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_21.hex_63.Def_CapacityGap_RegularizedClassicalCapacity
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sort

/-! Independent statement of the quantitative theorem for every admissible
alternating form, with the probability computed over all alternating forms. -/
noncomputable section
open scoped Classical Matrix
open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.Entropy Finset

namespace SMBitsReference

abbrev Forms (p m : ℕ) := {ij : Fin m × Fin m // ij.1 < ij.2} → ZMod p

def alternatingMatrix {p m : ℕ} (J : Forms p m) : Matrix (Fin m) (Fin m) (ZMod p) :=
  fun i j => if h : i < j then J ⟨(i,j),h⟩ else if h : j < i then -J ⟨(j,i),h⟩ else 0

/-- Vectors supported on the selected sites that pair to zero with the
entire supported coordinate space. -/
def supportedRadical {p m : ℕ} [Fact p.Prime] (J : Forms p m) (sites : Finset (Fin m)) :
    Submodule (ZMod p) (Fin m → ZMod p) :=
  let S := Submodule.span (ZMod p) (Pi.basisFun (ZMod p) (Fin m) '' (sites : Set (Fin m)))
  let B := (alternatingMatrix J).toBilin'
  { carrier := {x | x ∈ S ∧ ∀ y ∈ S, B x y = 0}
    zero_mem' := by simp
    add_mem' := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨S.add_mem hx hy, fun z hz => by simp [hx' z hz, hy' z hz]⟩
    smul_mem' := by
      rintro a x ⟨hx, h⟩
      exact ⟨S.smul_mem a hx, fun y hy => by simp [h y hy]⟩ }

/-- The Schur complement acts on words on sites of color 1, with queries
on sites of color 2 and the nonsingular core on sites of color 0. -/
def listRecovery {p m : ℕ} [Fact p.Prime] (J : Forms p m) (maxWords : ℕ) : Prop :=
  ∀ colors : Fin m → Fin 4,
    let sites (c : Fin 4) := univ.filter fun i => colors i = c
    let axes (c : Fin 4) := ((sites c).orderEmbOfFin rfl).toEmbedding
    let M := alternatingMatrix J
    let core := M.submatrix (axes 0) (axes 0)
    let Γ := M.submatrix (axes 2) (axes 1) -
      M.submatrix (axes 2) (axes 0) * core⁻¹ * M.submatrix (axes 0) (axes 1)
    (m : ℝ)/4 ≤ (sites 2).card → ((sites 1).card : ℝ)*Real.log p ≤ 200*m →
    IsUnit core.det → ∀ lists : Fin (sites 2).card → Finset (ZMod p),
    (∀ i, (lists i).card ≤ ⌈(p : ℝ)^((9 : ℝ)/10)⌉₊) →
    (univ.filter fun x : Fin (sites 1).card → ZMod p =>
      (7 : ℝ)/100*(sites 2).card ≤
        ((univ.filter fun i => Γ.toLin' x i ∈ lists i).card : ℝ)).card ≤ maxWords

def maxCandidates (p : ℕ) := p^⌈300*(p : ℝ)/Real.log p⌉₊

/-- Membership requires nonsingularity, a single-weight moment for tensor
powers of one Weyl representation, a bound on the one-use mean radical
and simultaneous list recovery. -/
def admissible {p m : ℕ} [Fact p.Prime] (J : Forms p m) (maxWords : ℕ) : Prop :=
  let h : ℝ := Nat.sqrt p
  let l := ((p : ℝ)-h)/((p : ℝ)+h^2-2*h)
  let u := ((p : ℝ)-h)/(h*((p : ℝ)-1))
  let B := (alternatingMatrix J).toBilin'
  let V := Fin m → ZMod p
  let D := Fin (p^(m/2))
  LinearMap.ker B = ⊥ ∧
    (∃ W : V → Matrix D D ℂ, W 0 = 1 ∧
      (∀ v w, W v * W w = ZMod.stdAddChar (B v w/2) • W (v+w)) ∧
      (∀ v, W (-v) = (W v)ᴴ) ∧ (∀ v, (W v).trace = if v=0 then (Fintype.card D : ℂ) else 0) ∧
      ∀ n : ℕ, ∀ ρ : DensityMatrix (Fin (n+1) → D),
        (∑ v : Fin ((n+1)*m) → ZMod p, u^(univ.filter (fun i => v i ≠ 0)).card *
          Complex.normSq (ρ.matrix * Matrix.of (fun i j : Fin (n+1) → D =>
            ∏ a, W (fun b => v (finProdFinEquiv (a,b))) (i a) (j a))).trace) ≤
          Real.exp ((((n+1)*m : ℕ) : ℝ)*
            (Real.log (1+((p:ℝ)-1)*u^2)/2 + (m:ℝ)^(-(1/8:ℝ))))) ∧
    (∑ b : Fin m → Bool, (∏ i, if b i then l else 1-l) *
      (Module.finrank (ZMod p) (supportedRadical J (univ.filter (fun i => b i = true))) : ℝ)) ≤
        Real.sqrt m ∧ listRecovery J maxWords

/-- The two channel formulas, the entropy deficit for all inputs of all
tensor powers, and the Bell bound against independently chosen code lengths. -/
def physicalRates (p m : ℕ) [Fact p.Prime] (δ : ℝ) (J : Forms p m) : Prop :=
  let h := Nat.sqrt p
  let l := ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h)
  let u := ((p : ℝ) - h) / ((h : ℝ)*((p : ℝ)-1))
  let θ := Real.logb 2 ((p : ℝ)/h)
  let V₂ := Real.logb 2 (1 + ((p : ℝ)-1)*u^2)/2
  let V₁ := l*θ - V₂
  let d := Fin (p^(m/2))
  let V := Fin m → ZMod p
  let F := Fin m → (ZMod p)ˣ
  let E := {q : Fin m × Fin m // q.1 < q.2}
  let B := fun v w : V =>
    ∑ q : E, J q * (v q.val.1 * w q.val.2 - v q.val.2 * w q.val.1)
  ∃ (W : V → Matrix d d ℂ) (v : V ≃ₗ[ZMod p] V),
    W 0 = 1 ∧
    (∀ x y, W x * W y = ZMod.stdAddChar (B x y/2) • W (x+y)) ∧
    (∀ x, W (-x) = (W x)ᴴ) ∧
    (∀ x, (W x).trace = if x=0 then (Fintype.card d : ℂ) else 0) ∧
    (∀ y w, B (v y) w = ∑ i, y i*w i) ∧
  ∃ U : V → unitary (Matrix d d ℂ), (∀ y, (U y : Matrix d d ℂ) = W (v y)) ∧
  ∃ P : KrausChannel d ((Fin m → Bool) × d) (Fin m → Bool × ZMod p),
  ∃ Q : KrausChannel d (F × d) (F × (Fin m → Fin h)),
    (∀ x b i j, P.kraus x (b,i) j =
      if (Prod.fst ∘ x) = b then
        (Real.sqrt (∏ t, (if (x t).1 then l else 1-l) / (p : ℝ)) : ℂ) *
          (U (fun t => if (x t).1 then 0 else (x t).2) : Matrix d d ℂ) i j
      else 0) ∧
    (∀ (x : F × (Fin m → Fin h)) a i j, Q.kraus x (a,i) j =
      if x.1 = a then
        (Real.sqrt ((Fintype.card (F × (Fin m → Fin h)) : ℝ)⁻¹) : ℂ) *
          (starRingEnd ℂ) ((U (fun t => (x.1 t : ZMod p) * ((x.2 t).val : ZMod p)) :
            Matrix d d ℂ) i j)
      else 0) ∧
    (∀ n : ℕ,
      let N := n+1
      let D := Fin N → d
      let G := Fin (N*m) → ZMod p
      ∃ A : G → unitary (Matrix D D ℂ),
        (∀ x i j, (A x : Matrix D D ℂ) i j =
          ∏ a, (U (fun t => x (finProdFinEquiv (a,t))) : Matrix d d ℂ) (i a) (j a)) ∧
        ∀ ρ : DensityMatrix D,
          (∑ b : Fin (N*m) → Bool, (∏ i, if b i then l else 1-l) *
            (Real.logb 2 (Fintype.card D) -
             ((KrausChannel.uniformUnitary (fun y : G =>
               A (fun i => if b i then 0 else y i))).output ρ).vonNeumann / Real.log 2)) ≤
            ((N*m : ℕ) : ℝ)*(V₁-δ)) ∧
    let T := FiniteQuantumChannel.ofKraus P
    let S := FiniteQuantumChannel.ofKraus Q
    let R := (m : ℝ)*l*θ
    T.regularizedHolevo ≤ (m : ℝ)*(V₁-δ) ∧
    S.regularizedHolevo ≤ (m : ℝ)*(V₂ + (m : ℝ)^(-(1/8 : ℝ))/Real.log 2) ∧
    (∀ r s : ℕ, normalizedPowerHolevo P r + normalizedPowerHolevo Q s +
      (m : ℝ)*δ/2 ≤ R) ∧
    T.regularizedHolevo + S.regularizedHolevo + (m : ℝ)*δ/2 ≤ R ∧
    R ≤ (P.tensor Q).holevoBits

end SMBitsReference


