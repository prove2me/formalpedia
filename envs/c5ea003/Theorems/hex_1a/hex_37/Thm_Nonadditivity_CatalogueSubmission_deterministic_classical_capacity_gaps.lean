-- Prove2me | Theorems.hex_1a.hex_37.Thm_Nonadditivity_CatalogueSubmission_deterministic_classical_capacity_gaps
-- name    : Nonadditivity.CatalogueSubmission.deterministic_classical_capacity_gaps
-- status  : Open
-- author  : @JWang226
-- created : 2026-12-03T23:48:19.888851+00:00
-- url     : https://prove2.me/theorems/1a37333e-3281-591e-bb8f-49b32b8218fc
-- title:
--   Extensive additivity gaps for the deterministic channel pair
-- statement:
--   Fix a prime $p$ with $\ln p\ge 10^8$ and an even $m$ at least the specified catalogue threshold. The catalogue determines the Weyl commutation form of a mask channel and a dilation channel. On this fixed pair, a Bell encoding and measurement on one joint use yield exactly $m\lambda\log_2(p/\lfloor\sqrt{p}\rfloor)$ bits. This exceeds the sum of the two individual regularized capacities by at least $m/(4p^{128})$ bits, uniformly in the two independently chosen positive blocklengths. The same lower bound holds for the classical-capacity gap, the one-use Holevo gap, and the minimum-output-entropy drop. The latter two are equal. The joint input and output dimensions are $p^m$ and $[2p(p-1)]^m$.
-- source:
--   Supplemental deterministic separation, Bell readout and three gaps. This platform statement combines the three repository theorems in the published Kraus-channel model. https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/CapacityGap/DeterministicSeparation.lean ; https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/CapacityGap/DeterministicMeasuredSeparation.lean ; https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/CapacityGap/DeterministicEntropyGap.lean ; https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/verification/nonadditive/deterministic/receipts.json

import Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue
import Definitions.hex_21.hex_63.Def_CapacityGap_RegularizedClassicalCapacity
open scoped Classical Matrix
open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.Entropy Finset

namespace Nonadditivity.CatalogueSubmission

theorem deterministic_classical_capacity_gaps (p H : ℕ) [Fact p.Prime]
    (big : 10^8 ≤ Real.log (p : ℝ)) (size : thresholdSize p ≤ 2*H) :
  let m := 2*H
  let J := ambient p H
  let h := Nat.sqrt p
  let l := ((p : ℝ) - h) / ((p : ℝ) + (h : ℝ)^2 - 2*h)
  let θ := Real.logb 2 ((p : ℝ)/h)
  let d := Fin (p^(m/2))
  let V := Fin m → ZMod p
  let F := Fin m → (ZMod p)ˣ
  let B := fun v w : V =>
    ∑ i, ∑ j, v i * J i j * w j
  ∃ (W : V → Matrix d d ℂ) (v : V ≃ₗ[ZMod p] V),
    W 0 = 1 ∧
    (∀ x y, W x * W y = ZMod.stdAddChar (B x y/2) • W (x+y)) ∧
    (∀ x, W (-x) = (W x)ᴴ) ∧
    (∀ x, (W x).trace = if x=0 then (Fintype.card d : ℂ) else 0) ∧
    (∀ y w, B (v y) w = ∑ i, y i*w i) ∧
  ∃ U : V → unitary (Matrix d d ℂ), (∀ y, (U y : Matrix d d ℂ) = W (-(v y))) ∧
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
    let T := FiniteQuantumChannel.ofKraus P
    let S := FiniteQuantumChannel.ofKraus Q
    let joint := P.tensor Q
    let C := FiniteQuantumChannel.ofKraus joint
    let rate := (m : ℝ) * l * θ
    let gap := (m : ℝ)/(4*(p : ℝ)^128)
    let holevoGain := joint.holevoBits - P.holevoBits - Q.holevoBits
    let entropyDrop := (P.minimumEntropy + Q.minimumEntropy - joint.minimumEntropy) / Real.log 2
    let amp := fun (a : V) (i : d × d) =>
      (Real.sqrt (1/(Fintype.card d : ℝ)) : ℂ) * (U a : Matrix d d ℂ) i.1 i.2
    ∃ code : V → DensityMatrix (d × d),
      (∀ a i j, (code a).matrix i j = amp a i * star (amp a j)) ∧
      let law := fun (a : V) (o : ((Fin m → Bool) × F) × V) =>
        (∑ i : d × d, ∑ j : d × d, star (amp o.2 i) *
          (joint.output (code a)).matrix ((o.1.1,i.1),(o.1.2,i.2))
            ((o.1.1,j.1),(o.1.2,j.2)) * amp o.2 j).re
      let weight := (Fintype.card V : ℝ)⁻¹
      let measured := (shannon (fun o => ∑ a, weight * law a o) -
        ∑ a, weight * shannon (law a)) / Real.log 2
      Fintype.card (d × d) = p^m ∧
      Fintype.card (((Fin m → Bool) × d) × (F × d)) = (2*p*(p-1))^m ∧
      measured = rate ∧
      (∀ r s : ℕ, normalizedPowerHolevo P r + normalizedPowerHolevo Q s + gap ≤ measured) ∧
      T.regularizedHolevo + S.regularizedHolevo + gap ≤ measured ∧
      measured ≤ joint.holevoBits ∧
      holevoGain = entropyDrop ∧
      gap ≤ C.regularizedHolevo - T.regularizedHolevo - S.regularizedHolevo ∧
      gap ≤ holevoGain ∧ gap ≤ entropyDrop := by sorry

end Nonadditivity.CatalogueSubmission
