-- Prove2me | Theorems.hex_f0.hex_c7.Thm_Formalism_MainNotions_BigCellDensity_orbJ_eq
-- name    : Formalism.MainNotions.BigCellDensity.orbJ_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:49.456209+00:00
-- url     : https://prove2.me/theorems/f0c7f44a-328b-5216-8615-1c3186b2f714
-- title:
--   Big Cell Density: orb J eq
-- statement:
--   The Big Cell Density construction uses the orb J eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BigCellDensity.lean#L621-L646
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BigCellDensity.lean#L621-L646

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] pairSp_borel
attribute [local instance] pairSpMt_borel

theorem Formalism.MainNotions.BigCellDensity.orbJ_eq {k0 r : ℕ} (L : LocBessel (k0 + 1) r) (Ds : Formalism.FourierDecayAlt.B.RealPlaceData (k0 + 1) r L.Wp L.Wq)
    (hc : L.c = cStd) (hκ0 : L.κN ≠ 0) (hκ1 : L.κN ≠ ⊤) (hz : Ds.z = L.z) (hz' : Ds.z' = L.z')
    (hπ : Ds.π = L.π) (hπ' : Ds.π' = L.π') (hW : Ds.μW = L.μW) (hN : Ds.μN = L.μN) (hW' : Ds.μW' = L.μW')
    {g : Matrix (Fin (2 * r + (k0 + 1) + 1)) (Fin (2 * r + (k0 + 1) + 1)) ℂ} (hg : g ∈ UH (Hpk (k0 + 1) r))
    (hrel : IsRelStab L g) {μ : Measure (Mt (k0 + 1) r)} [SFinite μ]
    (hconc : μ {x | Matrix.of x ∉ RStab (k0 + 1) r g} = 0) (hne : μ ≠ 0) {ν : Measure (PairSp (k0 + 1) r)}
    (hq : IsOrbQuot L g μ ν) (F : GramWordSpace.GFn L)
    (hcut : ∃ θ, Formalism.FourierDecayAlt.D.IsNormCut Ds g μ θ ∧
      Integrable (fun p => θ p • Formalism.FourierDecayAlt.D.orbIntegrand Ds g F p) Ds.μSS) :
    Formalism.FourierDecayAlt.D.orbJ Ds g μ F = OrbInt L F g ν := by sorry
