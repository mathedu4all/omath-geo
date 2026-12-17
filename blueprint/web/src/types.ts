export type Locale = 'en' | 'zh'

export type NodeStatus =
  | 'verified'
  | 'ready'
  | 'compiler_gap'
  | 'planned'
  | 'axiom'
  | 'definition'

export type VerificationTier =
  | 'mathlib_proved'
  | 'mathlib_backed'
  | 'open_conjecture'
  | 'axiom'
  | 'definition'

export interface BlueprintNode {
  id: string
  kind: 'theorem' | 'axiom' | 'definition'
  set: string
  status: NodeStatus
  verificationTier?: VerificationTier
  modelVerified?: boolean
  witnessAudited?: boolean
  mathlibTheorem?: string
  topics: string[]
  reference?: string
  difficulty?: string
  en: { name: string; statement: string }
  zh: { name: string; statement: string }
  deps: string[]
  usedBy: string[]
  hasProof: boolean
  leanVerified: boolean
  thmSource?: string
  leanStatement: string
  leanProof: string
  depth?: number
  unlocksCount?: number
  isNeutral?: boolean
  machineCodeSteps?: number
}

export interface BlueprintEdge {
  source: string
  target: string
  skeleton?: boolean
}

export interface ImplicitTask {
  id: string
  title_en: string
  title_zh: string
  statement_en: string
  statement_zh: string
  topics: string[]
  unlocksCount: number
  depth: number
}

export interface Track1Item {
  id: string
  title_en: string
  title_zh: string
  reference: string
  topics: string[]
  difficulty: string
  status: string
  prereqs: string[]
}

export interface Track2Item {
  id: string
  title_en: string
  title_zh: string
  failure_reason: string
  targets: string[]
  status: string
}

export interface BuiltinBatch {
  id: string
  domain: string
  count: number
  axioms: string[]
  status: string
}

export interface ModelSoundnessItem {
  id: string
  title_en: string
  title_zh: string
  status: string
  prereqs?: string[]
}

export interface BlueprintData {
  schema: number
  project: string
  repoUrl: string
  embedBaseUrl: string
  summary: {
    core_textbook_verified: number
    core_textbook_total: number
    closure_theorems_exported: number
    track1_open_theorems: number
    track2_compiler_gaps: number
    track3_builtin_axioms_remaining: number
    track3_builtin_axioms_proved: number
    track3_implicit_unproved: number
    track3_model_soundness_done: number
    track3_model_soundness_total: number
    graph_nodes: number
    graph_edges: number
    verified_nodes: number
    ready_nodes: number
    compiler_gap_nodes: number
    planned_nodes: number
    axiom_nodes: number
    definition_nodes: number
    implicit_ids: string[]
    neutral_geometry_count?: number
    euclidean_geometry_count?: number
    max_depth?: number
    skeleton_edges?: number
  }
  nodes: BlueprintNode[]
  edges: BlueprintEdge[]
  tracks: {
    track1_theorems: Track1Item[]
    track2_compiler: Track2Item[]
    implicit_tasks?: ImplicitTask[]
    track3_axioms: {
      implicit_unproved: string[]
      builtin_batches: BuiltinBatch[]
      model_soundness: ModelSoundnessItem[]
    }
  }
}

export type FlowKind =
  | 'given'
  | 'construct'
  | 'figure'
  | 'assume'
  | 'axiom'
  | 'step'
  | 'ref'
  | 'contra'
  | 'conclusion'

export interface AlgebraSubStep {
  tag?: 'prem' | 'op' | 'result' | string
  label: string
  text: string
}

export interface AlgebraDerivation {
  kind: string
  steps: AlgebraSubStep[]
}

export interface FlowRow {
  id: string
  kind: FlowKind
  text: string
  rule?: string
  rule_id?: string
  premises?: string[]
  case_id?: string
  case_index?: number
  case_when?: string
  derivation?: AlgebraDerivation
}

export interface FlowNode {
  id: string
  kind: FlowKind
  text: string
  rule?: string
  rule_id?: string
  children?: FlowNode[]
  root?: boolean
  case_id?: string
  case_index?: number
  case_when?: string
  derivation?: AlgebraDerivation
}

export interface FlowData {
  id: string
  goal: string
  tree: FlowNode
  rows: FlowRow[]
  unused_steps: string[]
  unused_givens: string[]
}
