-- Prove2me | Theorems.hex_e6.hex_0d.Thm_GlobalTheory_UnitFrameReal_gram_iff
-- name    : GlobalTheory.UnitFrameReal.gram_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:54:38.006517+00:00
-- url     : https://prove2.me/theorems/e60dbfcf-8b6b-5098-968b-3ee3e9f2d978
-- title:
--   Unit Frame Real: gram iff
-- statement:
--   The Unit Frame Real construction uses the gram iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameUnitCorrespondence.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameUnitCorrespondence.lean#L29-L40

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ae.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameUnitCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnitFrameReal

theorem GlobalTheory.UnitFrameReal.gram_iff {D : D7} (V : HSp D) (X : Data D.host.E V.rank) (hW : ModelW V rfl X) (ρ : D.what₂.Tau)
    (z : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    (gram (tauE D ρ) X.Gm z = diagonal fun a : Fin V.rank => ((sgn X.p0 (a : ℕ) : ℝ) : ℂ)) ↔
      zᴴ * gramAt D V ρ * z = diagonal fun c : Fin V.rank => if (c : ℕ) < X.p0 then (-1 : ℂ) else 1 := by sorry
