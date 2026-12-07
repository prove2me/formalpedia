-- Prove2me | Theorems.hex_f9.hex_91.Thm_WeilConjectures_CurveTrace_FiniteEnvelope_minimal_image_injective
-- name    : WeilConjectures.CurveTrace.FiniteEnvelope.minimal_image_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:31.82214+00:00
-- url     : https://prove2.me/theorems/f99160e8-ae6c-53d8-b4ac-886fd1f18f65
-- title:
--   Endomorphisms fixing $S$ are injective on a minimal image
-- statement:
--   Let $E$ be a finite $R$-module and $i:S\to E$. If $f$ fixes $i$ with image of minimal cardinality, then every $t$ fixing $i$ is injective on the image of $f$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bc.hex_02.Def_WeilConjectures_CurveTrace_PerfectFiniteInjectiveEnvelope

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.FiniteEnvelope
open CategoryTheory
variable {R : Type} [Ring R] {S E : Type*} [AddCommGroup S] [Module R S]
  [AddCommGroup E] [Module R E] [Finite E] (i : S →ₗ[R] E)

theorem WeilConjectures.CurveTrace.FiniteEnvelope.minimal_image_injective (f : E →ₗ[R] E)
    (hf : MinimalFor (fixes i) (fun t => Nat.card t.range) f)
    (t : E →ₗ[R] E) (ht : fixes i t) :
    Function.Injective (fun x : f.range => t x.val) := by sorry
