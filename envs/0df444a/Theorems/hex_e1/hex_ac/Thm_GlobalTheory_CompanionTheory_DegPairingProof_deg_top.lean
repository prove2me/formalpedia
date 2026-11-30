-- Prove2me | Theorems.hex_e1.hex_ac.Thm_GlobalTheory_CompanionTheory_DegPairingProof_deg_top
-- name    : GlobalTheory.CompanionTheory.DegPairingProof.deg_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:57:21.367372+00:00
-- url     : https://prove2.me/theorems/e1acead8-0f07-53ba-8862-1d9d3fd64ce8
-- title:
--   Deg Pairing Proof: deg top
-- statement:
--   The Deg Pairing Proof construction uses the deg top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L394-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean#L394-L419

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.DegPairingProof.deg_top (hF : MulF) (hI : MulI) (hB : DegBasisG) (x : GA E n) :
    deg x (⊤ : Submodule E (Fin n → E)) = -logAbs (x⁻¹ : GA E n).val.det := by sorry
