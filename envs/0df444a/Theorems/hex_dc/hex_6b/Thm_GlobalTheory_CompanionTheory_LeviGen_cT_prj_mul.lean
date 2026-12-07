-- Prove2me | Theorems.hex_dc.hex_6b.Thm_GlobalTheory_CompanionTheory_LeviGen_cT_prj_mul
-- name    : GlobalTheory.CompanionTheory.LeviGen.cT_prj_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:20:39.951589+00:00
-- url     : https://prove2.me/theorems/dc6b5c59-ca02-504b-b80c-e734dca7ef22
-- title:
--   Levi Gen: c T prj mul
-- statement:
--   The Levi Gen construction uses the c T prj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L292-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L292-L295

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}

theorem GlobalTheory.CompanionTheory.LeviGen.cT_prj_mul (hs : ∀ a, s (s a) = a) (hJ : cT s J = J) {d : Fin r → A} (hd : ∀ i, s (d i) = d i) :
    cT s (prj s J X Y d) * J = J * prj s J X Y d := by sorry
