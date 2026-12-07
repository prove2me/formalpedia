-- Prove2me | Theorems.hex_f6.hex_d7.Thm_GlobalTheory_CompanionTheory_LeviGen_exists_unit_of_comm
-- name    : GlobalTheory.CompanionTheory.LeviGen.exists_unit_of_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:22:15.751282+00:00
-- url     : https://prove2.me/theorems/f6d7b9f3-05c8-58cf-b270-7bf99bdd1701
-- title:
--   Levi Gen: exists unit of comm
-- statement:
--   The Levi Gen construction uses the exists unit of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L297-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L297-L309

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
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

theorem GlobalTheory.CompanionTheory.LeviGen.exists_unit_of_comm {m : ℕ} {Z W : Matrix (Fin n) (Fin m) A} (hWZ : cT s W * J * Z = 1)
    {G H : Matrix (Fin n) (Fin n) A} (hGH : G * H = 1) (hc : G * (Z * cT s W * J) = Z * cT s W * J * G)
    (hc' : H * (Z * cT s W * J) = Z * cT s W * J * H) : ∃ B : (Matrix (Fin m) (Fin m) A)ˣ, G * Z = Z * B.1 := by sorry
