-- Prove2me | Theorems.hex_f0.hex_7b.Thm_UmegakiDPI_tendsto_umegakiNorm_faithful_real
-- name    : UmegakiDPI.tendsto_umegakiNorm_faithful_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:51:04.055152+00:00
-- url     : https://prove2.me/theorems/f07b5023-9f60-5dbb-95ae-54e6c73d6a56
-- title:
--   Umegaki DPI: tendsto umegaki Norm faithful real
-- statement:
--   The Umegaki DPI construction uses the tendsto umegaki Norm faithful real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L490-L589
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/Continuity.lean#L490-L589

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

theorem UmegakiDPI.tendsto_umegakiNorm_faithful_real
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE ρ σ) :
    Filter.Tendsto
      (fun lam : ℝ =>
        umegakiNorm
          (((1 - lam : ℝ) : ℂ) • Φ.toFun ρ +
            ((lam * ((Tr ρ).re /
              (Module.finrank ℂ 𝒦 : ℝ)) : ℝ) : ℂ) • 1)
          (((1 - lam : ℝ) : ℂ) • Φ.toFun σ +
            ((lam * ((Tr σ).re /
              (Module.finrank ℂ 𝒦 : ℝ)) : ℝ) : ℂ) • 1))
      (𝓝[>] (0:ℝ)) (𝓝 (umegakiNorm
        (Φ.toFun ρ)
        (Φ.toFun σ))) := by sorry
