# The three cited inputs

The paper singles out three statements from the literature. Their formal counterparts are proved within the library. The references in the [manuscript](../source/main.tex) supply the mathematical context. The [statement ledger](coverage.json) gives the exact text and the [signatures](STATEMENTS.md) give the formal hypotheses.

## Input A · Polyakov–Alvarez formula

The relative determinant comes from the Dirichlet spectra. The [spectral ratio](../DiskDet/DiskAnomalyWeighting.lean#L713) and its [logarithm](../DiskDet/DiskAnomalyWeighting.lean#L717) give the [anomaly formula](../DiskDet/DiskAnomalyWeighting.lean#L732) under the zero total flux condition. This is the identity used in the cutoff weighting argument.

## Input B · Subcritical disk law

Start with the [subcritical strip law](../DiskDet/StripMovingExistence.lean#L75). Sampling a further point from the boundary length gives the [three-point chart](../DiskDet/StripMovingOrdinary.lean#L68). The [joint law](../DiskDet/StripInputB.lean#L89) includes the field, the entire normalized boundary measure and the perimeter bias. Restoring the independent bulk is essential to the field statement.

## Input C · Near-critical convergence

The [original chart](../DiskDet/StripInputC.lean#L37) retains the two distinguished strip ends. [Input C](../DiskDet/StripInputC.lean#L62) and the [convergence theorem](../DiskDet/StripInputC.lean#L75) compare the field and rescaled boundary measure jointly in that chart. The [cutoff characterization](../DiskDet/LocalCutoffTopology.lean#L52) describes the local field topology. Passing to three new marks is a subsequent operation.

The [proof guide](PROOF_GUIDE.md) follows these inputs into the main theorems. The [coverage table](PAPER_COVERAGE.md) links each individual statement to its proof.
