# Formalization of `doi:10.1112/mtk.70109`

> **Version formalized** · The [journal article](https://doi.org/10.1112/mtk.70109) (2026), pp. 1–15. Numbering and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *On the conjectured capillary Blaschke–Santaló inequality* by Carlos Cabezas-Moreno, Yingxiang Hu and Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *On the conjectured capillary Blaschke–Santaló inequality*
- **Authors** · Carlos Cabezas-Moreno, Yingxiang Hu and Mohammad N. Ivaki
- **Source** · *Mathematika* **72** (2026), e70109 · [DOI 10.1112/mtk.70109](https://doi.org/10.1112/mtk.70109)
- **Copyright** · © 2026 The Authors. University College London holds the exclusive publishing license.
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The formalization uses [capillary-lp-christoffel-minkowski](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/tree/f17797926fac88e2a7700a87b50fe28fe850b48a) and its dependencies.
- **Formalization license** · The project has no repository-wide license. Dependencies have their own licenses.

## Architecture

[CapillaryBS.lean](CapillaryBS.lean) imports the project. The paper uses $n$ for the ambient dimension. In Lean, we use $n$ horizontal coordinates and one vertical coordinate and write $c=\cos\theta$. The [general inequality](CapillaryBS/General.lean) applies to unconditional convex bodies. For [capillary hypersurfaces](CapillaryBS/Theorem.lean), we also prove the equality characterization. The case of even hypersurfaces without unconditional symmetry remains conjectural.

## Source Correspondence

<details>
<summary>Statements and proofs</summary>

- **§1** · We define the [capillary polar body](CapillaryBS/SurfacePolar.lean) by means of the inverse capillary Gauss map and compute its [volume](CapillaryBS/Polar.lean) in radial coordinates. For even hypersurfaces and acute angles, we prove the two [cone-volume formulas](CapillaryBS/ConeVolume.lean) on p. 3.
- **§2.1, Lemmas 2.1–2.3** · We compute the [support function of the reflected cap](CapillaryBS/Model.lean) and its [gauge](CapillaryBS/Cylindrical.lean) in (2.1). The [concavity in Lemma 2.1](CapillaryBS/Pairing.lean) implies [(2.2)](CapillaryBS/Tangent.lean). For Lemma 2.2 we compute the [support-function determinant](CapillaryBS/DualJacobian.lean) directly on each spherical part of the reflected cap and obtain the [Monge–Ampère measure](CapillaryBS/DualMongeAmpere.lean). In [Lemma 2.3](CapillaryBS/DualHessian.lean), we determine the image of the positive orthant under $DV$ by [comparing angles](CapillaryBS/DualAngularImage.lean). We use [strict convexity](CapillaryBS/DualStrictConvex.lean) for injectivity and the [inverse function theorem](CapillaryBS/DualStrict.lean) for the smoothness of the inverse.
- **§2.1, Theorem 1.1** · In logarithmic coordinates we apply the Prékopa–Leindler inequality to prove [(2.3)](CapillaryBS/FunctionalGeneral.lean). Taking $\Phi=p_K^2/2$ and [changing variables](CapillaryBS/Substitution.lean) by $y=DV(x)$, we obtain [(2.4)](CapillaryBS/General.lean). We then [reflect the capillary body](CapillaryBS/Capillary.lean) across the boundary hyperplane. The [equality case of Prékopa–Leindler at the midpoint](CapillaryBS/PLEquality.lean) yields a [diagonal transformation](CapillaryBS/Diagonal.lean). By the [contact angle condition at the rim](CapillaryBS/Rim.lean), this transformation is a dilation (Lemma 2.4).
- **§2.1, Corollary 2.5** · We apply [Jensen’s inequality](CapillaryBS/Jensen.lean) to the power and logarithmic integrals. In [either equality case](CapillaryBS/Corollary.lean), the support functions are proportional on the spherical cap. The [volume constraint](CapillaryBS/LensUnique.lean) then implies $K=C$.
- **§2.2, Theorem 1.2** · We vary the support function by $\psi=f\ell$. After [integration by parts](CapillaryBS/LinearVolume.lean) in the first variation, we compute the [second derivative of the volume product](CapillaryBS/LinearSecond.lean). Using the [identity for the centro-affine Laplacian](CapillaryBS/LinearLaplacian.lean), we rewrite the [second variation](CapillaryBS/Linear.lean) in terms of the cone-volume measure. [Theorem 1.2](CapillaryBS/Linearization.lean) follows from Theorem 1.1.
- **§3, Examples 1 and 2** · For obtuse angles, we prove that [both volume products tend to infinity](CapillaryBS/Examples.lean). In [Example 1](CapillaryBS/ExampleOne.lean) we verify the $C^{1,1}$ regularity and contact angle and estimate the polar volume on [the patch used on p. 12](CapillaryBS/ExampleOnePolar.lean). For the [truncated ellipse](CapillaryBS/ObliqueCurve.lean) in Example 2, we use [(3.1)](CapillaryBS/ObliqueAngles.lean) and symmetry to [estimate the integral](CapillaryBS/ObliqueIntegral.lean) on an arc of length $b^{-3}$. A [separate proof](CapillaryBS/Oblique.lean) estimates the area of a sector directly.

</details>

## Formalization Notes

### The gauge of $C$, p. 5

For $x\neq 0$, the condition $x/\lambda\in C$ should read $x/\lambda\in\partial C$ for [uniqueness](CapillaryBS/Cylindrical.lean) of $\lambda\gt 0$. The next display uses the boundary equation.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins the dependencies.

[Verify.lean](Verify.lean) checks the source modules, axioms and proof dependencies.

[Replay.lean](Replay.lean) rechecks every declaration in `CapillaryBS` in the Lean kernel over the external imports.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import CapillaryBS
open CapillaryBS

#check theorem_1_1_general
#check theorem_1_1
#check theorem_1_2
#check corollary_2_5

#print axioms theorem_1_1_general
#print axioms theorem_1_1
#print axioms theorem_1_2
#print axioms corollary_2_5
```

</details>
