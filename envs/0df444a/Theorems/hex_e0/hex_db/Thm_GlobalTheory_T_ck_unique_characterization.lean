-- Prove2me | Theorems.hex_e0.hex_db.Thm_GlobalTheory_T_ck_unique_characterization
-- name    : GlobalTheory.T.ck_unique_characterization
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:47:30.332947+00:00
-- url     : https://prove2.me/theorems/e0dbc745-dac6-5e19-b5a7-d183d876d23a
-- title:
--   T: ck unique characterization
-- statement:
--   The T construction uses the ck unique characterization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkUniqueCharacterizationStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkUniqueCharacterizationStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterization
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterizationStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ck_unique_characterization : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (E E' : B.X.Modules) (φ : B.GenIso E E') (r k : ℕ), GlobalTheory.VB.IsVB E r → GlobalTheory.VB.IsVB E' r → IsCk p φ r k (ckP p φ r k) ∧ (∀ f, IsCk p φ r k f → f = ckP p φ r k) ∧ ∀ (P : GlobalTheory.Vert.Model.FlagPair φ r) (Q : PicSym B.X), ckP p φ r k Q = ck (P.toFPair p) k Q := by sorry
