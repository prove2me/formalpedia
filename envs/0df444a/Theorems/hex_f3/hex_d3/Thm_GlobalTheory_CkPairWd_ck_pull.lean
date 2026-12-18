-- Prove2me | Theorems.hex_f3.hex_d3.Thm_GlobalTheory_CkPairWd_ck_pull
-- name    : GlobalTheory.CkPairWd.ck_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:25:14.30461+00:00
-- url     : https://prove2.me/theorems/f3d33779-99b6-532d-9c78-f8cf01a5e1ed
-- title:
--   Ck Pair Wd: ck pull
-- statement:
--   The Ck Pair Wd construction uses the ck pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkUniqueCharacterization.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkUniqueCharacterization.lean#L43-L59

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowupStatement
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFlagPairIndependentStatement
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
import Definitions.hex_ea.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalCommonRefinementModelsStatement
import Definitions.hex_6f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreDegreeMultiplicativeStatement
import Definitions.hex_da.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullbackStatement
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullbackCompositeStatement
import Definitions.hex_2f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterization
import Theorems.hex_85.hex_7f.Thm_GlobalTheory_Adelic_LinSys_comp_str
import Theorems.hex_75.hex_4e.Thm_GlobalTheory_ZM_Amp_comp_str
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CkPairWd
open GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime]
  [CharZero O] [CharP (ResidueField O) p]

theorem GlobalTheory.CkPairWd.ck_pull {B B₁ : Vert.Model O} (hB : IsNormalScheme B.X) (h : Hom B₁ B) (h0 : h.relDim = 0)
    {E E' : B.X.Modules} {φ : B.GenIso E E'} {F F' : B₁.X.Modules} {ψ : B₁.GenIso F F'} {r : ℕ}
    (P : FlagPair φ r) (P₁ : FlagPair ψ r)
    (hx : ∀ i, (P₁.toFPair p).x i = smallPull h.f ((P.toFPair p).x i))
    (hx' : ∀ i, (P₁.toFPair p).x' i = smallPull h.f ((P.toFPair p).x' i))
    (hD : ∀ i, (P₁.toFPair p).Dv i = vPullQ h.comp_str ((P.toFPair p).Dv i)) (k : ℕ) (y : PicSym B.X) :
    ck (P₁.toFPair p) k (picSymPull h.f y) = h.fibreDeg 1 * ck (P.toFPair p) k y := by sorry
