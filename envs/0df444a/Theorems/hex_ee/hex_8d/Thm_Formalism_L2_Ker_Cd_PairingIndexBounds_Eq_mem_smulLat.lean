-- Prove2me | Theorems.hex_ee.hex_8d.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_mem_smulLat
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.mem_smulLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T12:09:44.251656+00:00
-- url     : https://prove2.me/theorems/ee8d482e-4c82-5d8d-81f5-40c1490b602e
-- title:
--   Eq: mem smul Lat
-- statement:
--   The Eq construction uses the mem smul Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MemSmulLat.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MemSmulLat.lean#L14-L16

import Definitions.hex_4b.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_GMConjTranspose
import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : Car}

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.mem_smulLat {n : ℕ} (γ : Matrix (Fin n) (Fin n) D.host.E) (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E))
    (x : Fin n → D.host.E) : x ∈ SDLat.smulLat γ L ↔ ∃ w ∈ L, γ *ᵥ w = x := by sorry
