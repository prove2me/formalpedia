-- Prove2me | Theorems.hex_dc.hex_43.Thm_OAI_Lech_ReesRoot_thickeningZ_euler
-- name    : OAI.Lech.ReesRoot.thickeningZ_euler
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-27T23:22:48.747702+00:00
-- url     : https://prove2.me/theorems/dc437372-3da1-44fe-8878-ac7b02fedd45
-- title:
--   OAI.Lech.ReesRoot.thickeningZ_euler: intermediate lemma from OpenAI, Lech's multiplicity conjecture (result family 194)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Lech.dutta_domain`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Lech's multiplicity conjecture (result family 194)*, OpenAI Math Release, September 23, 2026, result family 194, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0), ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Lech.ReesRoot`, with `open CategoryTheory CategoryTheory.Limits HomologicalComplex ProductSourceCover`):
--
--   ```lean
--   theorem thickeningZ_euler (N : ℕ) :
--       finiteHomologyEuler ell (thickeningZ I z hz m N) 0 n=
--         ∑ j∈Finset.range N,finiteHomologyEuler ell (exceptionalZ I z hz (raise m j)) 0 n
--   ```
--
--   **Definitions.** The statement is written with `OAI.Lech.TorsionLength` (definitions bundle `OAIQ032L000` of this split); `OAI.Lech.ProductSourceCover.Chart` and `OAI.Lech.ReesRoot.raise` (definitions bundle `OAIQ032L007` of this split); `OAI.Lech.finiteHomologyEuler` (definitions bundle `OAIQ032L013` of this split); `OAI.Lech.TorsionLength.DirectSumZero` (definitions bundle `OAIQ032L017` of this split); `OAI.Lech.ReesRoot.exceptionalZ` (definitions bundle `OAIQ032L035` of this split); `OAI.Lech.ReesRoot.thickeningZ` (definitions bundle `OAIQ032L037` of this split).
--
--   **Used by.** The proof of `OAI.Lech.ReesRoot.quotientAtTotal_euler` of this split imports it.
-- source:
--   OpenAI, Lech's multiplicity conjecture (result family 194), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 194; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Lechs-multiplicity-conjecture-September-23-2026/paper.pdf; Apache License 2.0)

import Mathlib
import Definitions.hex_7c.hex_3e.Def_OAIQ032L037

section

attribute [-instance] _root_.OAI.Lech.FrobeniusIntermediate.instCharPSubtypeMemSubring_solutions _root_.OAI.Lech.Koszul.single_linear _root_.OAI.Lech.PerfectDomainStages.domainAlgebra _root_.OAI.Lech.RootTower.perfectAlgebra _root_.OAI.Lech.RootTower.perfectBaseAlgebra _root_.OAI.Lech.RootTower.perfectDomain _root_.OAI.Lech.RootTower.perfectFractionAlgebra _root_.OAI.Lech.RootTower.perfectNormal _root_.OAI.Lech.RootTower.perfectOriginalAlgebra _root_.OAI.Lech.RootTower.powerSeriesCharP _root_.OAI.Lech.extendScalars_additive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace Lech.ReesRoot
open CategoryTheory CategoryTheory.Limits HomologicalComplex ProductSourceCover
universe u
variable {R : Type u} [CommRing R] (I : Ideal R) {n : ℕ}
  (z : Fin (n+1) → R) (hz : ∀ j,z j∈I) (m : Fin n → ℤ)

variable (hgen : Ideal.span (Set.range z)=I)

variable [LinearOrder (Chart n)] (ell : TorsionLength I) (hds : ell.DirectSumZero)
  (hmu : ell.value (ModuleCat.of R (R ⧸ I))≠⊤)
  (ha : ∀ a : ℕ,0<a → ell.value (ModuleCat.of R
    (R ⧸ Ideal.span (Set.range (fun i => z i^a))))=a^(n+1) • ell.value (ModuleCat.of R (R ⧸ I)))

include hgen hds hmu ha in

theorem thickeningZ_euler (N : ℕ) :
    finiteHomologyEuler ell (thickeningZ I z hz m N) 0 n=
      ∑ j∈Finset.range N,finiteHomologyEuler ell (exceptionalZ I z hz (raise m j)) 0 n := by
  sorry

end Lech.ReesRoot

end

end OAI
end
