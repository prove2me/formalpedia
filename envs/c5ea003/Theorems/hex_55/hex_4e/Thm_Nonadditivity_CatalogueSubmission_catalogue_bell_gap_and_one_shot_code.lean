-- Prove2me | Theorems.hex_55.hex_4e.Thm_Nonadditivity_CatalogueSubmission_catalogue_bell_gap_and_one_shot_code
-- name    : Nonadditivity.CatalogueSubmission.catalogue_bell_gap_and_one_shot_code
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-04T21:07:38.476491+00:00
-- url     : https://prove2.me/theorems/554e4ea0-7d5b-5c2b-bc76-b9b062b2f12a
-- title:
--   Extensive superadditivity of the classical capacity of quantum channels
-- statement:
--   Fix a prime $p$ with $\ln p\ge336$. Use starting width $b_*=p^2+1$ and any even $m$ at least the square of the catalogue period at that width. The catalogue specifies a single pair of channels. A Bell encoding and measurement on one joint use yield at least $C(P)+C(Q)+m/(2p)$ bits, even when the two separate blocklengths are optimized independently. The same margin lower-bounds the classical-capacity gap, the one-use Holevo gap, and the minimum-output-entropy drop. The last two quantities coincide.
--
--   For the same pair and a single joint use, there is a code whose logarithmic message count is at least $C(P)+C(Q)+m/(2p)$ bits. For every message the decoding error is at most $\exp[-mg^2/(8W^2)]+2^{-mg/4}$, where $g=1/(2p)$ and $W=\log_2(p/\lfloor\sqrt p\rfloor)$. At fixed $p$ this error bound tends to zero exponentially as the channel size grows.
-- source:
--   Theorem 1 and Corollary 2, stated together in the mission’s Kraus-channel notation. https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/7e14d9a8d2f86991f0e60b56933a0c045f4c62ba/lean/CapacityGap/CatalogueWideTheorem.lean ; https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/7e14d9a8d2f86991f0e60b56933a0c045f4c62ba/lean/CapacityGap/CatalogueWideOneShot.lean ; https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/7e14d9a8d2f86991f0e60b56933a0c045f4c62ba/PROOF-PATH.md

import Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue
import Definitions.hex_21.hex_63.Def_CapacityGap_RegularizedClassicalCapacity
open scoped Classical Matrix
open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.Entropy Finset

namespace Nonadditivity.CatalogueSubmission

theorem catalogue_bell_gap_and_one_shot_code (p H : ℕ) [Fact p.Prime]
    (big : 336 ≤ Real.log (p : ℝ)) (size : (period p ((p^2+1)/2))^2 ≤ 2*H) :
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
    let gap := (m : ℝ)/(2*(p : ℝ))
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
      gap ≤ holevoGain ∧ gap ≤ entropyDrop ∧
      let g := 1 / (2*(p : ℝ))
      let ε := Real.exp (-(m : ℝ)*g^2/(8*θ^2)) + (2 : ℝ)^(-(m : ℝ)*g/4)
      ∃ j : ℕ, ∃ encode : (Fin j → ZMod p) → V,
        ∃ decode : (((Fin m → Bool) × F) × V) → Option (Fin j → ZMod p),
          T.regularizedHolevo + S.regularizedHolevo + gap ≤
            Real.logb 2 (Fintype.card (Fin j → ZMod p) : ℝ) ∧
          ∀ u, (∑ o, law (encode u) o * (if decode o = some u then 0 else 1)) ≤ ε := by sorry

end Nonadditivity.CatalogueSubmission
