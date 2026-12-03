-- Prove2me | Theorems.hex_ee.hex_37.Thm_Formalism_MainNotions_N_K_CoefT_PsiJ_mk
-- name    : Formalism.MainNotions.N.K.CoefT.PsiJ_mk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:41:02.159305+00:00
-- url     : https://prove2.me/theorems/ee37b8b0-5c49-55f2-bcd1-e0111ac8f3ce
-- title:
--   Coef T: Psi J mk
-- statement:
--   The Coef T construction uses the Psi J mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLocallyConstant.lean#L242-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/H1MapMemLocallyConstant.lean#L242-L243

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_3e.hex_99.Def_Formalism_AdmissibleDesigns_H1MapMemLocallyConstant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset IsLocalRing Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.GaloisCohomology
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.CoefT
open Formalism.MainNotions.N.K.ShaT
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
variable {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[l] O)

theorem Formalism.MainNotions.N.K.CoefT.PsiJ_mk (j : ι) (x : ℚ_[l]) :
    PsiJ l O b j (QZ.mk l x) = Submodule.Quotient.mk (iotaK l O x * algebraMap O (FractionRing O) (b j)) := by sorry
