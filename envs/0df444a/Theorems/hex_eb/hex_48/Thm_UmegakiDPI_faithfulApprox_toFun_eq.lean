-- Prove2me | Theorems.hex_eb.hex_48.Thm_UmegakiDPI_faithfulApprox_toFun_eq
-- name    : UmegakiDPI.faithfulApprox_toFun_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:51:09.75322+00:00
-- url     : https://prove2.me/theorems/eb48016d-1ee9-5640-b27f-0bf09215ab9b
-- title:
--   Umegaki DPI: faithful Approx to Fun eq
-- statement:
--   The Umegaki DPI construction uses the faithful Approx to Fun eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L466-L488
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L466-L488

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem UmegakiDPI.faithfulApprox_toFun_eq {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {τ : L ℋ} (hτ : 0 ≤ τ) :
    (faithfulApprox Φ lam hlam0 hlam1).toFun τ =
      ((1 - lam : ℝ) : ℂ) • Φ.toFun τ +
        ((lam * ((Tr τ).re /
          (Module.finrank ℂ 𝒦 : ℝ)) : ℝ) : ℂ) • (1 : L 𝒦) := by sorry
