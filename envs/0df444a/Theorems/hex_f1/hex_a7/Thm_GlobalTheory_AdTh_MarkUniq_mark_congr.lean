-- Prove2me | Theorems.hex_f1.hex_a7.Thm_GlobalTheory_AdTh_MarkUniq_mark_congr
-- name    : GlobalTheory.AdTh.MarkUniq.mark_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:51:45.742338+00:00
-- url     : https://prove2.me/theorems/f1a73f3a-75d7-5973-a572-3632fa78f77b
-- title:
--   Mark Uniq: mark congr
-- statement:
--   The Mark Uniq construction uses the mark congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryComponentFrameMarkingUniformisation.lean#L75-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DictionaryComponentFrameMarkingUniformisation.lean#L75-L111

import Mathlib
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueLinearLiftUniformisedFibres
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0CompLinear
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_bd.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArchimedeanMatrixUnitaryContinuousMultiplicativeStatement
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_26.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryComponentFrameMarkingUniformisation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.MarkUniq
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {s : KA l →+* ℂ} {g g' : ℕ} {ty : Fin g → (E →+* ℂ)} {ty' : Fin g' → (E →+* ℂ)}

theorem GlobalTheory.AdTh.MarkUniq.mark_congr {J : Type} (e : Fin g ≃ J) (e' : Fin g' ≃ J) (F : FamilyUnif Xo s ty) (F' : FamilyUnif Xo s ty')
    (i : Fin F.n) (i' : Fin F'.n) (P : (F.Di i).La →+ (Fin g → ℂ)) (P' : (F'.Di i').La →+ (Fin g' → ℂ))
    (hP : IsPeriod (F.Di i) ty P) (hP' : IsPeriod (F'.Di i') ty' P') (x : Sp ℂ ⟶ Xo.X) (hx : x = F.u i P)
    (hx' : x = F'.u i' P') (u : J → (Sp (DualNumber ℂ) ⟶ Xo.univ.t.G.left))
    (hu : ∀ j, u j ≫ Xo.univ.t.G.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ x)
    (h1 : ∀ j, IsDerivAt0 (fun z => (F.ex i P z).left) (Pi.single (e.symm j) 1) (u j))
    (h2 : ∀ j, IsDerivAt0 (fun z => (F'.ex i' P' z).left) (Pi.single (e'.symm j) 1) (u j))
    (gam : (F.Di i).La → (F'.Di i').La) (hg : ∀ a j, P' (gam a) j = P a (e.symm (e' j))) :
    ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La),
      ∃ b, gam (F.t i a) = F'.t i' a + l.M • b := by sorry
