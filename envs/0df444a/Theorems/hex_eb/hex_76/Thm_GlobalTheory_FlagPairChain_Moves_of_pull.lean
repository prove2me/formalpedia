-- Prove2me | Theorems.hex_eb.hex_76.Thm_GlobalTheory_FlagPairChain_Moves_of_pull
-- name    : GlobalTheory.FlagPairChain.Moves.of_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:16:55.818494+00:00
-- url     : https://prove2.me/theorems/eb769c23-6896-52aa-a384-accf108a282e
-- title:
--   Moves: of pull
-- statement:
--   The Moves construction uses the of pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L121-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairConnectedNormal.lean#L121-L132

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowup
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_71.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsomorphismPullbackCompStatement
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagPairSubbundleCompatStatement
import Definitions.hex_c4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairConnectedNormal
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_fb.hex_d4.Thm_GlobalTheory_FlagChain_Moves_of_pull
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_44.hex_11.Thm_GlobalTheory_PolFan_IsStrict_of_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory GlobalTheory.FlagPairChain
open GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.FlagChain GlobalTheory.FlagPairExists
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.FlagPairChain.Moves.of_pull {B B₁ : Model O} {E E' : B.X.Modules} {φ : B.GenIso E E'} {r : ℕ}
    {P : FlagPair φ r} {n : Fin (r + 1)} {H H' : B.X.Modules} {κ : H ⟶ E} {κ' : H' ⟶ E'}
    (f : Hom B₁ B) (hf : f.relDim = 0)
    (h : Moves (pairPull f.comp_str P) n ((Scheme.Modules.pullback f.f).map κ)
      ((Scheme.Modules.pullback f.f).map κ')) : Moves P n κ κ' := by sorry
