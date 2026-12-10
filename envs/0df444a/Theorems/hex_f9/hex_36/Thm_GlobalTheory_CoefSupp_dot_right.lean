-- Prove2me | Theorems.hex_f9.hex_36.Thm_GlobalTheory_CoefSupp_dot_right
-- name    : GlobalTheory.CoefSupp.dot_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T04:53:23.590314+00:00
-- url     : https://prove2.me/theorems/f9365ab3-4fa8-5fe5-8193-a658ac99cdaa
-- title:
--   Coef Supp: dot right
-- statement:
--   The Coef Supp construction uses the dot right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSupportPartialFourierIntegral.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSupportPartialFourierIntegral.lean#L50-L52

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_97.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdeles
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_87.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportPartialFourierIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open IsDedekindDomain
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CoefSupp
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.CoefSupp.dot_right (a : κ → Af F) (z : κ → AF F) :
    z ⬝ᵥ (fun i => pairA F 0 (a i)) = pairA F 0 ((fun i => (z i).2) ⬝ᵥ a) := by sorry
