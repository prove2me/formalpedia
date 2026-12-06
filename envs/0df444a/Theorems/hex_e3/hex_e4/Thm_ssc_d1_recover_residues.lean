-- Prove2me | Theorems.hex_e3.hex_e4.Thm_ssc_d1_recover_residues
-- name    : ssc_d1_recover_residues
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:21.342729+00:00
-- url     : https://prove2.me/theorems/e3e40554-2d91-51f6-8e3f-b10dd77d9225
-- title:
--   Tapered reconstruction from finite modular inputs to a finite modular output
-- statement:
--   Given the local coefficients in their node-specific residue rings, the explicit reconstruction takes their least nonnegative representatives and returns exactly the target residue of the value at zero. Only coefficients of index below the local order are used.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, reconstruction from finite residues. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_92.hex_ea.Def_SscResidues

theorem ssc_d1_recover_residues {a : ℕ} (u M p : ℕ) (hu : 0 < u) (uM : u≤M)
    (rep : Ssc.D1.Grid a → ℤ) (lift : ∀ z, (rep z:Ssc.D1.Grid a)=z)
    (F : Polynomial ℚ) (degree : F.natDegree≤M*(2*2^a-1)) (integral : F.eval 0 ∈ Ssc.D1.dyadicIntegers)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    let h := (3*M+u-1)/u
    let order := fun t => h*(u-Ssc.D1.gridLevel t)
    let nodes := (Finset.univ.erase 0).filter (fun t => 0<order t)
    let exact := fun t => F.comp (Polynomial.C (rep t:ℚ)+Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X)
    (∀ t ∈ nodes, ∀ k < order t, ∃ x : Ssc.D1.dyadicIntegers, (x:ℚ)=(exact t).coeff k ∧
      Ssc.D1.residueHom (Ssc.D1.nodePrecision u M p t) x=data t k) →
    Ssc.D1.recoverResidues u M p rep data = Ssc.D1.rationalResidue p (F.eval 0) := by sorry
