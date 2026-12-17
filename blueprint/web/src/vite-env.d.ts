/// <reference types="vite/client" />

declare module 'cytoscape-dagre' {
  import type { Ext } from 'cytoscape'
  const dagre: Ext
  export default dagre
}

declare module 'cytoscape-fcose' {
  import type { Ext } from 'cytoscape'
  const fcose: Ext
  export default fcose
}
