-- Prove2me | Theorems.hex_dc.hex_83.Thm_GlobalTheory_CompanionTheory_EllIso_deg_bot
-- name    : GlobalTheory.CompanionTheory.EllIso.deg_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:55:45.889806+00:00
-- url     : https://prove2.me/theorems/dc83f012-269b-5554-8430-50fe811e6753
-- title:
--   Ell Iso: deg bot
-- statement:
--   The Ell Iso construction uses the deg bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EllipticTermOfIsotropic.lean#L224-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EllipticTermOfIsotropic.lean#L224-L228

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_c4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticTermOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open Polynomial NumberField
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.EllIso.deg_bot (x : GA E n) : deg x (⊥ : Submodule E (Fin n → E)) = 0 := by sorry
