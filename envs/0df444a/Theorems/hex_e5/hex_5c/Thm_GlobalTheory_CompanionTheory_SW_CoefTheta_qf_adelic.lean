-- Prove2me | Theorems.hex_e5.hex_5c.Thm_GlobalTheory_CompanionTheory_SW_CoefTheta_qf_adelic
-- name    : GlobalTheory.CompanionTheory.SW.CoefTheta.qf_adelic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:10:57.573347+00:00
-- url     : https://prove2.me/theorems/e55ce017-0349-5cb2-94eb-faba7da630ae
-- title:
--   Coef Theta: qf adelic
-- statement:
--   The Coef Theta construction uses the qf adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L238-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RealQuadraticFormLemma.lean#L238-L244

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_a1.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCountStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_71.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CoefTheta
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.SW.CoefTheta.qf_adelic {B : Matrix ι ι F} {gf : Matrix ι ι (A F)} (hO : gfᵀ * Bf B * gf = Bf B) (z : ι → F) :
    qf (hf F) (Bf B) (gf *ᵥ fun j => algebraMap F (A F) (z j)) =
      algebraMap F (A F) (qf (1 / 2 : F) B z) := by sorry
