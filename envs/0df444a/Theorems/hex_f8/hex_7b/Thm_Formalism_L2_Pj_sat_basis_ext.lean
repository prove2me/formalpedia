-- Prove2me | Theorems.hex_f8.hex_7b.Thm_Formalism_L2_Pj_sat_basis_ext
-- name    : Formalism.L2.Pj.sat_basis_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:39:31.291388+00:00
-- url     : https://prove2.me/theorems/f87bb90b-c9b4-424d-bb3e-28f5cad81dc6
-- title:
--   Pj: sat basis ext
-- statement:
--   The Pj construction uses the sat basis ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L18-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/SatLeaves.lean#L18-L57

import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Module
variable {V : Type} [CommRing V] [IsDomain V] [IsPrincipalIdealRing V]

theorem Formalism.L2.Pj.sat_basis_ext {m d : ℕ} (u : Fin m → Fin d → V) (hli : LinearIndependent V u)
    (hsat : ∀ (v : Fin d → V) (a : V), a ≠ 0 → a • v ∈ Submodule.span V (Set.range u) →
      v ∈ Submodule.span V (Set.range u)) :
    ∃ (w : Fin d → Fin d → V) (emb : Fin m ↪ Fin d), (∀ i, w (emb i) = u i) ∧
      ∀ v : Fin d → V, ∃! a : Fin d → V, ∀ j, ∑ k, a k * w k j = v j := by sorry
