-- Prove2me | Theorems.hex_e3.hex_c6.Thm_GlobalTheory_Mem_LocTriv_ev_part_not_mem
-- name    : GlobalTheory.Mem.LocTriv.ev_part_not_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:55:11.94804+00:00
-- url     : https://prove2.me/theorems/e3c66438-7731-44e9-9aec-a52cb1996ae3
-- title:
--   Loc Triv: ev part not mem
-- statement:
--   The Loc Triv construction uses the ev part not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdeleCharacterTrivialOnLocalUnits.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdeleCharacterTrivialOnLocalUnits.lean#L61-L64

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_1c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoOfForallIntegral
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Filter Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LocTriv
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.LocTriv.ev_part_not_mem (a : Ideles L) {S : Finset (HeightOneSpectrum (𝓞 L))} {w : HeightOneSpectrum (𝓞 L)}
    (hw : w ∉ S) : ev w (part a S : AdeleRing (𝓞 L) L) = 1 := by sorry
