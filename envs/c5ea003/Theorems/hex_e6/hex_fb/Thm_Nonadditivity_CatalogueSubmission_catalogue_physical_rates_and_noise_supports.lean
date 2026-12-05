-- Prove2me | Theorems.hex_e6.hex_fb.Thm_Nonadditivity_CatalogueSubmission_catalogue_physical_rates_and_noise_supports
-- name    : Nonadditivity.CatalogueSubmission.catalogue_physical_rates_and_noise_supports
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-04T22:54:09.603727+00:00
-- url     : https://prove2.me/theorems/e6fb4c76-91e2-58da-aaf9-33c10c502a11
-- title:
--   Separate capacity bounds and noise support sizes for the catalogue Bell measurement
-- statement:
--   Fix a prime $p$ with $\ln p\ge336$ and an eligible even catalogue size $m$ at starting width $p^2+1$. For the mask and dilation channels in coordinates, a single Bell measurement achieves $m\lambda\log_2(p/\lfloor\sqrt p\rfloor)$ bits, exceeding the regularized separate capacities by at least $m/(2p)$. The same margin applies to the three additivity gaps. In addition, for message label $a$ the probability of outcome $(f,a+z)$ is a nonnegative mass $w(f,z)$ independent of $a$, supported on a known set $S_f$. There is a message dimension $j$ with $\log_2(p^j)\ge C(P)+C(Q)+m/(2p)$ such that
--   $$\sum_f \Pr(f)\min\{1,(p^j-1)|S_f|/p^m\}\le \exp[-mg^2/(8W^2)]+2^{-mg/4},$$
--   where $g=1/(2p)$ and $W=\log_2(p/\lfloor\sqrt p\rfloor)$. This scalar inequality is the input to the linear coding argument.
-- source:
--   Theorem 1 and Corollary 2, physical-channel and error estimates prior to choosing a code. https://github.com/JWang226/Non-additivity-of-Classical-Capacities/tree/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap

import Definitions.hex_e9.hex_e1.Def_CapacityGap_DeterministicCatalogue
import Definitions.hex_21.hex_63.Def_CapacityGap_RegularizedClassicalCapacity
open scoped Classical Matrix
open Nonadditivity.Channels Nonadditivity.ActualConsequences Nonadditivity.RegularizedHolevo
open Nonadditivity.Entropy Finset

namespace Nonadditivity.CatalogueSubmission

theorem catalogue_physical_rates_and_noise_supports (p H : ℕ) [Fact p.Prime]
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
      ∃ j : ℕ, ∃ support : ((Fin m → Bool) × F) → Finset V,
      ∃ mass : ((Fin m → Bool) × F) → V → ℝ,
        T.regularizedHolevo + S.regularizedHolevo + gap ≤
          Real.logb 2 (Fintype.card (Fin j → ZMod p) : ℝ) ∧
        (∀ f z, 0 ≤ mass f z) ∧ (∀ f z, z ∉ support f → mass f z = 0) ∧
        (∀ a f z, law a (f, a + z) = mass f z) ∧
        (∑ f, (∑ z, mass f z) * min 1
          ((((p ^ j - 1 : ℕ) : ℝ) * (support f).card) / (p : ℝ)^m)) ≤ ε := by sorry

end Nonadditivity.CatalogueSubmission
