-- Prove2me | Theorems.hex_e0.hex_be.Thm_GlobalTheory_OpenPrinc_incl_mem_intV
-- name    : GlobalTheory.OpenPrinc.incl_mem_intV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:33:31.484484+00:00
-- url     : https://prove2.me/theorems/e0be19e7-ee43-5b85-98ae-c4654fd960ea
-- title:
--   Open Princ: incl mem int V
-- statement:
--   The Open Princ construction uses the incl mem int V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenCongruenceSubgroupPreservesPrincipalLattice.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenCongruenceSubgroupPreservesPrincipalLattice.lean#L93-L95

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_44.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatMulIntegralAlt
import Definitions.hex_7a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenCongruenceSubgroupPreservesPrincipalLattice
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.OpenPrinc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.OpenPrinc.incl_mem_intV (v : HeightOneSpectrum (𝓞 F)) {e : E} (he : IsIntegral ℤ e) :
    inclE (v.adicCompletion F) e ∈ intV E v := by sorry
