-- Prove2me | Theorems.hex_e3.hex_56.Thm_UpperTheory_constantTerm_heckeOperator_eq_sum_satake
-- name    : UpperTheory.constantTerm_heckeOperator_eq_sum_satake
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:56:55.041532+00:00
-- url     : https://prove2.me/theorems/e356f5a5-cc19-56c5-a80b-d40203300e86
-- title:
--   Upper Theory: constant Term hecke Operator eq sum satake
-- statement:
--   The Upper Theory construction uses the constant Term hecke Operator eq sum satake property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ConstantTermHeckeOperatorEqSumSatake.lean#L13-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ConstantTermHeckeOperatorEqSumSatake.lean#L13-L39

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_45.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
import Definitions.hex_ce.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkLocal
import Definitions.hex_3c.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_SumInner
import Definitions.hex_45.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_MatBlock
import Definitions.hex_b4.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_Gl2LocalToAdelicEmbedding
import Definitions.hex_83.hex_c1.Def_Development_AutomorphicArithmetic_WhittakerHecke_BlockDiagonalEqLeviEmbedding
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_37.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceB
import Definitions.hex_03.hex_63.Def_Development_AutomorphicArithmetic_WhittakerHecke_ConstantTermHeckeOperatorEqSumSatake
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin GlobalTheory.LFun Formalism.UG Formalism.UG.P
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.constantTerm_heckeOperator_eq_sum_satake :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (w : Pl E) (ϖ : w.adicCompletion E) (hϖ : ϖ ∈ Ov E w) (hu : IsUnifV E w ϖ)
      [Fintype (satakeRes (Ov E w) ⟨ϖ, hϖ⟩)] (j : ℕ), j ≤ r + s → ∀ φ : Sm E (r + s), Umg φ → (∀ k ∈ KGL w (r + s), rw (r + s) w k φ = φ) → ∀ (x : GA E r) (m : GA E s),
      AutomorphicForm.constantTerm r (heckeVec (rw (r + s) w) (KGL w (r + s)) (Tj ℂ (r + s) (Ov E w) ϖ j) φ).1 (lev (Ad E) r s (x, m)) =
        ∑ p : Fin (r + 1) × Fin (s + 1), UpperTheory.V.Cj.S.coef (qV E w) r s j p *
          ∑ i₁ : SatakeIdx w hϖ (n := r) p.1, ∑ i₂ : SatakeIdx w hϖ (n := s) p.2,
            AutomorphicForm.constantTerm r φ.1 (lev (Ad E) r s (x * finGL E r (locGL E r w (satakeB w hϖ hu i₁)), m * finGL E s (locGL E s w (satakeB w hϖ hu i₂)))) := by sorry
