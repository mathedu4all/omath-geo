# Multi-stage Dockerfile for OMathGeo Blueprint static site (geo.omath.fun)

FROM python:3.12-slim-bookworm AS data-builder
WORKDIR /app
RUN pip install --no-cache-dir pyyaml sympy
COPY lib/ lib/
COPY lean/ lean/
COPY blueprint/tasks.yaml blueprint/tasks.yaml
COPY scripts/build_blueprint_data.py scripts/build_blueprint_data.py
RUN python3 scripts/build_blueprint_data.py --out blueprint/web/public/data

FROM node:22-alpine AS web-builder
WORKDIR /app/blueprint/web
COPY blueprint/web/package.json blueprint/web/package-lock.json ./
RUN npm ci
COPY blueprint/web/ ./
COPY --from=data-builder /app/blueprint/web/public/data ./public/data
RUN npm run build

FROM nginx:alpine AS runner
COPY --from=web-builder /app/blueprint/web/dist /usr/share/nginx/html
RUN printf 'server {\n\
    listen 80;\n\
    server_name _;\n\
    root /usr/share/nginx/html;\n\
    index index.html;\n\
    gzip on;\n\
    gzip_types text/plain text/css application/javascript application/json application/xml text/xml image/svg+xml;\n\
    location /assets/ { expires 30d; add_header Cache-Control "public, immutable"; }\n\
    location /data/ { expires 5m; add_header Cache-Control "public, max-age=300"; }\n\
    location ~* ^/(robots\.txt|sitemap\.xml|llms\.txt|favicon\.svg|og-cover\.png)$ { expires 1h; add_header Cache-Control "public, max-age=3600"; }\n\
    location / { try_files $uri $uri.html $uri/ /index.html; }\n\
}\n' > /etc/nginx/conf.d/default.conf
EXPOSE 80
