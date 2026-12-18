import { useEffect, useState } from 'react'
import { Link, NavLink, Route, Routes, useLocation } from 'react-router-dom'
import { BlueprintGraph } from './components/BlueprintGraph'
import { LandingPage } from './components/LandingPage'
import { TheoremDetail } from './components/TheoremDetail'
import { TracksView } from './components/TracksView'
import { PlaygroundView } from './components/PlaygroundView'
import { detectLocale, UI } from './i18n'
import { useSeo } from './seo'
import type { BlueprintData, Locale } from './types'

export default function App() {
  const [locale, setLocale] = useState<Locale>(detectLocale)
  const [data, setData] = useState<BlueprintData | null>(null)
  const [menuOpen, setMenuOpen] = useState(false)
  const [embedByLocale, setEmbedByLocale] = useState<{ en: Set<string>; zh: Set<string> }>({
    en: new Set(),
    zh: new Set(),
  })
  const location = useLocation()
  const isLanding = location.pathname === '/'

  useSeo(location.pathname, locale, data)

  useEffect(() => {
    setMenuOpen(false)
  }, [location.pathname])

  useEffect(() => {
    fetch('/data/blueprint.json')
      .then((r) => r.json())
      .then((d: BlueprintData) => {
        const embedBase = window.location.hostname.endsWith('mathcrowd.cn')
          ? 'https://omath.mathcrowd.cn'
          : d.embedBaseUrl
        const patched = { ...d, embedBaseUrl: embedBase }
        setData(patched)
        // Populate from local blueprint.json (no cross-origin manifest fetch needed)
        const localIds = new Set(d.nodes.filter((n) => n.hasProof).map((n) => n.id))
        setEmbedByLocale({ en: localIds, zh: localIds })
      })
  }, [])

  const toggleLocale = () => {
    const next: Locale = locale === 'en' ? 'zh' : 'en'
    setLocale(next)
    localStorage.setItem('omath_geo_locale', next)
  }

  const t = UI[locale]

  if (!data) {
    return <div style={{ padding: 24 }}>Loading OMathGeo Blueprint…</div>
  }

  const s = data.summary
  const pct = (num: number, den: number) => (den > 0 ? Math.round((num / den) * 100) : 0)
  const builtinsTotal = s.track3_builtin_axioms_proved + s.track3_builtin_axioms_remaining
  const primTotal = s.mathlib_backed_nodes ?? s.mathlib_unproved_backed ?? 41
  const primDone = s.mathlib_unproved_backed ?? primTotal

  return (
    <div className="app-shell">
      <header className="topbar">
        <Link to="/" className="brand">
          <span className="brand-title">{t.title}</span>
          <span className="brand-subtitle">{t.subtitle}</span>
        </Link>

        <div className="topbar-right">
          <nav
            id="primary-nav"
            aria-label={locale === 'zh' ? '主导航' : 'Primary Navigation'}
            className={`nav-links ${menuOpen ? 'open' : ''}`}
          >
            <NavLink to="/" end onClick={() => setMenuOpen(false)}>
              {t.navHome}
            </NavLink>
            <NavLink to="/graph" onClick={() => setMenuOpen(false)}>
              {t.navGraph}
            </NavLink>
            <NavLink to="/tracks" onClick={() => setMenuOpen(false)}>
              {t.navTracks}
            </NavLink>
            <NavLink to="/playground" onClick={() => setMenuOpen(false)}>
              {t.navPlayground}
            </NavLink>
            <a href={`${data.repoUrl}/blob/main/docs/DSL.md`} target="_blank" rel="noreferrer">
              {t.navDocs}
            </a>
            <a href={`${data.repoUrl}/blob/main/docs/AXIOMS.md`} target="_blank" rel="noreferrer">
              {t.navAxioms}
            </a>
            <a href={data.repoUrl} target="_blank" rel="noreferrer">
              {t.navRepo}
            </a>
          </nav>

          <button
            type="button"
            className="lang-btn"
            onClick={toggleLocale}
            aria-label={locale === 'en' ? 'Switch to Chinese' : '切换到英文'}
          >
            {locale === 'en' ? '中文' : 'EN'}
          </button>

          <button
            type="button"
            className="menu-toggle"
            onClick={() => setMenuOpen((v) => !v)}
            aria-expanded={menuOpen}
            aria-controls="primary-nav"
            aria-label={locale === 'zh' ? '切换导航菜单' : 'Toggle navigation menu'}
          >
            {menuOpen ? '✕' : '☰'}
          </button>
        </div>
      </header>

      {!isLanding && (
        <section className="metrics-strip" aria-label={locale === 'zh' ? '蓝图进度指标' : 'Blueprint progress metrics'}>
          <div className="metric-card">
            <div className="metric-head">
              <span className="metric-title">{t.coreTextbook}</span>
              <span className="metric-val" style={{ color: '#15803d' }}>
                {s.core_textbook_verified}/{s.core_textbook_total} ({pct(s.core_textbook_verified, s.core_textbook_total)}%)
              </span>
            </div>
            <div className="bar-track">
              <div className="bar-fill" style={{ width: `${pct(s.core_textbook_verified, s.core_textbook_total)}%`, background: '#16a34a' }} />
            </div>
          </div>

          <div className="metric-card">
            <div className="metric-head">
              <span className="metric-title">{t.openTheorems}</span>
              <span className="metric-val" style={{ color: '#1d4ed8' }}>
                {(s.track0_starter_theorems ?? 0) > 0
                  ? `${s.track0_starter_theorems} starter · ${s.track1_open_theorems} open`
                  : `${s.track1_open_theorems} open`}
              </span>
            </div>
            <div className="bar-track">
              <div className="bar-fill" style={{ width: '100%', background: '#93c5fd' }} />
            </div>
          </div>

          <div className="metric-card">
            <div className="metric-head">
              <span className="metric-title">{t.compilerGaps}</span>
              <span className="metric-val" style={{ color: '#15803d' }}>
                {s.mathlib_exported_nodes ?? s.closure_theorems_exported} ✓
              </span>
            </div>
            <div className="bar-track">
              <div className="bar-fill" style={{ width: '100%', background: '#22c55e' }} />
            </div>
          </div>

          <div className="metric-card">
            <div className="metric-head">
              <span className="metric-title">{t.axiomReduction}</span>
              <span className="metric-val" style={{ color: '#0f766e' }}>
                {s.track3_builtin_axioms_proved}/{builtinsTotal} ({pct(s.track3_builtin_axioms_proved, builtinsTotal)}%)
              </span>
            </div>
            <div className="bar-track">
              <div className="bar-fill" style={{ width: `${pct(s.track3_builtin_axioms_proved, builtinsTotal)}%`, background: '#0d9488' }} />
            </div>
          </div>

          <div className="metric-card">
            <div className="metric-head">
              <span className="metric-title">{t.modelSoundness}</span>
              <span className="metric-val" style={{ color: '#0369a1' }}>
                {primDone}/{primTotal} ({pct(primDone, primTotal)}%)
              </span>
            </div>
            <div className="bar-track">
              <div className="bar-fill" style={{ width: `${pct(primDone, primTotal)}%`, background: '#0284c7' }} />
            </div>
          </div>
        </section>
      )}

      <main className="app-main">
        <Routes>
          <Route path="/" element={<LandingPage data={data} locale={locale} />} />
          <Route path="/graph" element={<BlueprintGraph data={data} locale={locale} />} />
          <Route path="/tracks" element={<TracksView data={data} locale={locale} />} />
          <Route path="/playground" element={<PlaygroundView locale={locale} />} />
          <Route
            path="/t/:id"
            element={<TheoremDetail data={data} locale={locale} embedAvailableIds={embedByLocale[locale]} />}
          />
        </Routes>
      </main>
    </div>
  )
}
