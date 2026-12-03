-- Prove2me | Theorems.hex_fe.hex_9d.Thm_Formalism_L2_Col_DecoSet_smul_mem_dnSet
-- name    : Formalism.L2.Col.DecoSet.smul_mem_dnSet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:59:25.772259+00:00
-- url     : https://prove2.me/theorems/fe9d1deb-5392-5dfa-873b-69ecd9e3dac9
-- title:
--   Deco Set: smul mem dn Set
-- statement:
--   The Deco Set construction uses the smul mem dn Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1425-L1437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1425-L1437

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.DecoSet.smul_mem_dnSet (a : UF E n × GLG E n SG) (P : ST) (q : 𝓞 E)
    (d d' : DecoSet E n ST SG) : a • d' ∈ (a • d).dnSet P q ↔ d' ∈ d.dnSet P q := by sorry
