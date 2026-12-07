-- Prove2me | Theorems.hex_fe.hex_7b.Thm_GlobalTheory_CompanionTheory_LeviGen_IsComm_comm_prj
-- name    : GlobalTheory.CompanionTheory.LeviGen.IsComm.comm_prj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:25.287479+00:00
-- url     : https://prove2.me/theorems/fe7bc8e4-bf81-56a4-8e02-befc41a63076
-- title:
--   Is Comm: comm prj
-- statement:
--   The Is Comm construction uses the comm prj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L262-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L262-L263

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
variable {G : Matrix (Fin n) (Fin n) A}

theorem GlobalTheory.CompanionTheory.LeviGen.IsComm.comm_prj {d : Fin r → A} (hd : IsComm s J X Y G d) : G * prj s J X Y d = prj s J X Y d * G := by sorry
