-- Prove2me | Theorems.hex_f6.hex_13.Thm_GlobalTheory_CompanionTheory_BruhatIw_eich_mem_iw
-- name    : GlobalTheory.CompanionTheory.BruhatIw.eich_mem_iw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:14:59.672843+00:00
-- url     : https://prove2.me/theorems/f6138e61-53cb-59ad-9181-26786f3ceae3
-- title:
--   Bruhat Iw: eich mem iw
-- statement:
--   The Bruhat Iw construction uses the eich mem iw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwasawaBruhatDecomposition.lean#L414-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwasawaBruhatDecomposition.lean#L414-L438

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_8f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatIw
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}

theorem GlobalTheory.CompanionTheory.BruhatIw.eich_mem_iw (hσv : ∀ x, Valued.v (σ x) = Valued.v x) {p : Fin n} {z : Fin n → L} {T : GU σ n}
    (hT : mat T = eichM σ p z) (h1 : ∀ c, Valued.v (z c) ≤ 1) (h2 : ∀ c, c < p → Valued.v (z c) < 1) :
    T ∈ IwU σ n := by sorry
