-- Prove2me | Theorems.hex_dc.hex_de.Thm_APSCounting893_Main_generator_sampled_resultant_coefficient_zero_in_ch
-- name    : APSCounting893.Main.generator_sampled_resultant_coefficient_zero_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:23:06.793354+00:00
-- url     : https://prove2.me/theorems/dcde8840-43ab-5742-9861-dc3546124a3d
-- title:
--   Uniform finite-extension coefficient-zero language for the actual sampled circuit resultant
-- statement:
--   There are a polynomial-time computable binary coefficient radix $B$ and one total language $L$ in the Counting Hierarchy with the following uniform property.
--
--   Let $C$ be any valid division-free rational circuit with $n$ inputs and $n+1$ outputs. Let $F$ be any integer polynomial tuple whose rational coefficient lift is the tuple represented by $C$. Append arbitrary integer power-basis parameter coordinates, with block length $b$. For every prime $p$ and every positive-degree monic polynomial $f$ over $\mathbb F_p$, reduce the coefficients and evaluate the power-basis generator in $\mathbb F_p[z]/(f)$. Construct the actual auxiliary resultant $R$ using these normalization, line-direction and separating parameters and common homogenizing degree $2^{|C_{\mathrm{gates}}|+1}$. Then
--   $$
--   L(\operatorname{query}(C,\mathrm{parameters},b,p,f,t))
--   \iff [\epsilon^{e_0}w^{e_1}t^{e_2}T^{e_3}]R=0,
--   \qquad e_i=\left\lfloor t/B^i\right\rfloor\bmod B.
--   $$
--   All original words and coefficient indices are explicitly delimited in the query. The same language and radix construction work for all characteristics, finite extensions, circuits and sample values. No image-dimension or genericity hypothesis is required for coefficient access, and the input polynomials and resultant are never required in expanded form.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 6.4 and proof, printed pp. 25–26; actual auxiliary resultant equation (5.3), printed p. 21; finite-field power-basis extension in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Mathlib.Algebra.Polynomial.OfFn
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.generator_sampled_resultant_coefficient_zero_in_ch :
    ∃ (B : Word → ℕ) (L : Language),
      ComputableTidilyInPolyTime B encBits encNat ∧ InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        let x := frame (C.encode++encodeList encodeInt xs)++b.bits
        let delta := 2^(C.gates.length+1)
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
            f.Monic → 0<f.natDegree →
            let rho : Polynomial ℤ →+* AdjoinRoot f :=
              (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
            let params := fun j => rho ((@Polynomial.ofFn ℤ _ (fun a b => Classical.propDecidable (a=b)) b (fun r : Fin b => (xs[j*b+r.val]?).getD 0)))
            let R := auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
              (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
              (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta)
            ∀ t : ℕ,
              L (pairWord (frame x++t.bits) (encodeNat p++encodeList encodeNat
                ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
                R.coeff (Finsupp.equivFunOnFinite.symm
                  (fun i : Fin 4 => t/(B x)^i.val%B x))=0 := by sorry
