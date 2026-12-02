-- Prove2me | Theorems.hex_e9.hex_72.Thm_P2M_Formalism_BasicNotions_Examples__NZ_standardBaseSide_latticeDefined_db34b7820e04
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_standardBaseSide_latticeDefined_db34b7820e04
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:42:34.228934+00:00
-- url     : https://prove2.me/theorems/e972973e-85bd-5760-aac1-504b884dbbcf
-- title:
--   P2 M Formalism Basic Notions Examples  NZ standard Base Side lattice Defined db34b7820e04: P2 M Formalism Basic Notions Examples  NZ standard Base Side lattice Defined db34b7820e04
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ standard Base Side lattice Defined db34b7820e04 construction uses the P2 M Formalism Basic Notions Examples  NZ standard Base Side lattice Defined db34b7820e04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L151-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean#L151-L151

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable (D : D7) (c : CentralCharacterOne D) (hO : OFull D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE)
include hO

theorem P2M_Formalism_BasicNotions_Examples__NZ_standardBaseSide_latticeDefined_db34b7820e04 : (standardBaseSide D c).s.RRDef := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«standardBaseSide_latticeDefined» := P2M_Formalism_BasicNotions_Examples__NZ_standardBaseSide_latticeDefined_db34b7820e04
