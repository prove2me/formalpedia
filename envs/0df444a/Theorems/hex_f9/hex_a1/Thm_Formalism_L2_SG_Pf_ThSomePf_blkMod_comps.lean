-- Prove2me | Theorems.hex_f9.hex_a1.Thm_Formalism_L2_SG_Pf_ThSomePf_blkMod_comps
-- name    : Formalism.L2.SG.Pf.ThSomePf.blkMod_comps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:08:37.287037+00:00
-- url     : https://prove2.me/theorems/f9a16f06-172e-5c8e-b9a7-506478dbfc3c
-- title:
--   Th Some Pf: blk Mod comps
-- statement:
--   The Th Some Pf construction uses the blk Mod comps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L435-L453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L435-L453

import Mathlib
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_d4.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThSomePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ThSomePf
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.LocUnramB
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}

theorem Formalism.L2.SG.Pf.ThSomePf.blkMod_comps (p : PlF D) (sg : Loc.SplitAt (D.s.atP p).Fp (D.s.atP p).Ep (D.s.atP p).cj (Loc.resChar p))
    (hsD : (D.s.atP p).split = some sg) (T T' : ℕ) (ζ : D.host.E) :
    p1 sg.e (blkMod δ T T' p (D.R.rS + 1) 1 ζ) =
        (p1 sg.e ((D.s.atP p).ιE ζ) + (T : (D.s.atP p).Fp)) * (sg.q : (D.s.atP p).Fp)⁻¹ ∧
      p2 sg.e (blkMod δ T T' p (D.R.rS + 1) 1 ζ) =
        -(p2 sg.e ((D.s.atP p).ιE ζ) + (T' : (D.s.atP p).Fp)) * (sg.q : (D.s.atP p).Fp)⁻¹ := by sorry
