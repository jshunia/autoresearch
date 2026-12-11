import KLDefectFibres
import KLMaskSelection
import KLTransferQuotient
import KLTransferGraph
import KLTopQuotient
import KLWordDivision
import KLJointDivision
import KLOrderedQuotient
import KLCoxeterLetters
import KLLabelWitness
import KLMaskWitness
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let decls := [
    ``ProofGraph.KLTransfer.divideGluedPair,
    ``ProofGraph.KLTransfer.dividePrefix,
    ``ProofGraph.KLTransfer.nestedLabels,
    ``ProofGraph.KLTransfer.oneNewLabel,
    ``ProofGraph.KLTransfer.sharedReflection,
    ``ProofGraph.KLTransfer.defectExponent,
    ``ProofGraph.KLTransfer.flipMonomial,
    ``ProofGraph.KLTransfer.oppositeRoot,
    ``ProofGraph.KLTransfer.transferImage,
    ``ProofGraph.KLTransfer.detectedSchur,
    ``ProofGraph.KLTransfer.headQuotient,
    ``ProofGraph.KLTransfer.soleHead,
    ``ProofGraph.KLTransfer.solveFiber,
    ``ProofGraph.KLTransfer.hitGraph,
    ``ProofGraph.KLTransfer.imageGraph,
    ``ProofGraph.KLTransfer.shearNormalForm,
    ``ProofGraph.KLTransfer.topQuotientFinrank,
    ``ProofGraph.KLTransfer.divideAlongWord,
    ``ProofGraph.KLTransfer.cancelAlongWord,
    ``ProofGraph.KLTransfer.cancelDistinctRoot,
    ``ProofGraph.KLTransfer.divideGluedModule,
    ``ProofGraph.KLTransfer.orderedRank,
    ``ProofGraph.KLRoots.coxeterWordDivision,
    ``ProofGraph.KLLabels.separationReachesOrigin,
    ``ProofGraph.KLLabels.uniqueSelectedMask,
    ``ProofGraph.KLLabels.selectionDescends
  ]
  for decl in decls do
    let axioms ← collectAxioms decl
    unless axioms.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {axioms}"
    logInfo m!"{decl} uses {axioms}"
