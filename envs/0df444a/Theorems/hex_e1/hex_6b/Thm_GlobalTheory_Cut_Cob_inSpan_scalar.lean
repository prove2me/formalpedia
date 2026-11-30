-- Prove2me | Theorems.hex_e1.hex_6b.Thm_GlobalTheory_Cut_Cob_inSpan_scalar
-- name    : GlobalTheory.Cut.Cob.inSpan_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:49:29.573431+00:00
-- url     : https://prove2.me/theorems/e16b6978-13fc-46d6-b9c0-27e3dbfe9916
-- title:
--   Cob: in Span scalar
-- statement:
--   The Cob construction uses the in Span scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCoboundariesAmongBlockCocyclesLe.lean#L126-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthCoboundariesAmongBlockCocyclesLe.lean#L126-L128

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Definitions.hex_76.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCoboundariesAmongBlockCocyclesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Cob
variable {D : D7} {i : D.nd.Loc} {X' : Type} {T' : Subalgebra (D.nd.O i) (X' → D.nd.O i)}
  {rep : X' → (GE D.nd →* MatN D.nd i)}

theorem GlobalTheory.Cut.Cob.inSpan_scalar {f : X' → D.nd.O i} (hf : f ∈ T') :
    InSpan D.nd i T' rep fun x' => f x' • (1 : MatN D.nd i) := by sorry
