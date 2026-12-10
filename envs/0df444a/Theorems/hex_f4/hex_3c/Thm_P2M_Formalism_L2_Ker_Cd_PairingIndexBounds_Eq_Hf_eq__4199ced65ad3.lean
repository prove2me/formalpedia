-- Prove2me | Theorems.hex_f4.hex_3c.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Hf_eq__4199ced65ad3
-- name    : P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Hf_eq__4199ced65ad3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:09:23.298785+00:00
-- url     : https://prove2.me/theorems/f43c250f-805a-5a1c-a0e2-736b0e74b4aa
-- title:
--   P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq Hf eq  4199ced65ad3: P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq Hf eq  4199ced65ad3
-- statement:
--   The P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq Hf eq  4199ced65ad3 construction uses the P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq Hf eq  4199ced65ad3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MemSmulLat.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MemSmulLat.lean#L97-L98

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
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Hf_eq__4199ced65ad3 (T : TaylorLogMetric.Tor D) {N N' : ℕ} (z w : TaylorLogMetric.VC D N N') :
    TaylorLogMetric.Hf D T z w = Ker.formV (TaylorLogMetric.area T.abelian₂) D.what₂.Tau N N' z w := by sorry

alias «Formalism».«L2».«Ker».«Cd».«PairingIndexBounds».«Eq».«Hf_eq'» := P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Hf_eq__4199ced65ad3
