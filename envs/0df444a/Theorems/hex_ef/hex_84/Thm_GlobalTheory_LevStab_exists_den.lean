-- Prove2me | Theorems.hex_ef.hex_84.Thm_GlobalTheory_LevStab_exists_den
-- name    : GlobalTheory.LevStab.exists_den
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:30:18.237869+00:00
-- url     : https://prove2.me/theorems/ef847e65-a287-5b77-94a6-47bed60395ba
-- title:
--   Lev Stab: exists den
-- statement:
--   The Lev Stab construction uses the exists den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlobLatCompanOfLev.lean#L61-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GlobLatCompanOfLev.lean#L61-L84

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_28.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSDLatLatK
import Definitions.hex_39.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlobLatCompanOfLev
import Theorems.hex_5d.hex_13.Thm_Formalism_L2_G_Cmp_exists_den
import Theorems.hex_a2.hex_79.Thm_Formalism_L2_G_Triv_exists_den
import Theorems.hex_84.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_exists_den
import Theorems.hex_31.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_exists_den
import Theorems.hex_5a.hex_46.Thm_Formalism_MainNotions_Gaps_LevGap_exists_den
import Theorems.hex_a8.hex_19.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_den_6be64aadeaa6
import Theorems.hex_e6.hex_01.Thm_PI_DIP_exists_den
import Theorems.hex_2c.hex_08.Thm_PI_SelfDualLoc_W_ND_exists_den
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
import Theorems.hex_b2.hex_dd.Thm_UpperTheory_Reformulated_B_ExistsDenominatorThird_exists_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LevStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
local notation "ιA" => Formalism.UG.inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.LevStab.exists_den (Q : HeightOneSpectrum (𝓞 E)) (B : GL (Fin N) E) (Λ : Submodule (𝓞 E) (Fin N → E)) (hΛ : Λ.FG)
    (hB : mvL B (stdAt E N Q) = Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal Λ) :
    ∃ t ∈ Q.asIdeal.primeCompl, ∀ x ∈ Λ, t • x ∈ mvL B (stdLat E N) := by sorry
