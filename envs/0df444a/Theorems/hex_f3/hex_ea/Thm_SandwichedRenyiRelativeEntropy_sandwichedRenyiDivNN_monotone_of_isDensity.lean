-- Prove2me | Theorems.hex_f3.hex_ea.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone_of_isDensity
-- name    : SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_monotone_of_isDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:41:08.708567+00:00
-- url     : https://prove2.me/theorems/f3ea8570-a180-5384-92ce-19ec960da0fa
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Renyi Div NN monotone of is Density
-- statement:
--   Representative code for Theorem 1 of the paper.
--
--   Source: arXiv:2607.05492v1, main.tex:1656–1663. The paper assumes both
--   `ρ` and `σ` are density operators and additionally that `σ` is positive
--   definite. In particular, `ρ` may be singular and no output PD hypothesis
--   is imposed. The conclusion uses the extended-real divergence; it is a
--   specialization of `sandwichedRenyiDivNN_monotone`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Theorem1.lean#L24-L34
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Theorem1.lean#L24-L34

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
import Definitions.hex_2f.hex_7f.Def_Quantum_QuantumEntropy_SandwichedRenyi_Theorem1
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel
universe u

theorem SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_monotone_of_isDensity
    {ℋ 𝒦 : Type u} [Qudit ℋ] [Nontrivial ℋ] [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦) {α : ℝ}
    (hα_ge : (1 : ℝ) / 2 ≤ α) (hα_ne1 : α ≠ 1)
    {ρ σ : L ℋ} (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (_hσpd : IsPositiveDefinite σ) :
    sandwichedRenyiDivNN α (Φ.toFun ρ) (Φ.toFun σ) ≤
      sandwichedRenyiDivNN α ρ σ := by sorry
