-- Prove2me | Theorems.hex_ef.hex_96.Thm_APSCounting893_Main_sampled_coefficient_language_restriction
-- name    : APSCounting893.Main.sampled_coefficient_language_restriction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:05:23.387324+00:00
-- url     : https://prove2.me/theorems/ef9623b3-6b1e-5f78-b942-9d598b8ec696
-- title:
--   Counting-hierarchy restriction to actual reduced-circuit sample inputs
-- statement:
--   Let $\rho(x,e)$ be any total four-variable rational coefficient representation whose exact coefficient bit language belongs to the counting hierarchy. Restrict this representation to actual sampled inputs $x=\operatorname{encodeSample}(I,\theta)$, where $I$ is a reduced rational circuit and $\theta$ is an arbitrary integer sample tuple. Then
--   $$\operatorname{SampledCoeffBits}(\rho\!\upharpoonright_{\mathrm{samples}})\in\mathrm{CH}.$$
--
--   A reduced circuit has positive input arity, one more output than inputs, valid division-free rational circuit semantics, and image dimension equal to its input arity. Its sample tuple has the prescribed coordinate count. The restricted language is false on query words admitting no such input witness. This isolates the exact valid-input restriction needed to pass from a total coefficient oracle to the sampled resultant coefficient language.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Lemma 6.1 (uniform image-dimension computation), printed pp. 24–25, and Theorem 6.4, printed pp. 25–26, exact coefficient-bit access on reduced-circuit sampled inputs. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the valid-input restriction step for that coefficient-language interface.

import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.sampled_coefficient_language_restriction (rho : CoefficientRepresentation 3)
    (hBits : InCountingHierarchy (CoefficientBitLanguage rho)) :
    InCountingHierarchy (SampledCoefficientBitLanguage
      (fun (I : ReducedCircuit) (theta : SampleTuple I) (e : Fin 4 →₀ ℕ)=>rho (encodeSample I theta) e)) := by sorry
